#!/usr/bin/env python3
"""Pure exact rational all-degree verifier for the Table 1 1D Delsarte LP benchmarks.

Verifies frozen rational primal and dual certificates in `verify/lp_certificates_1d.json`
using exact `fractions.Fraction` + SymPy arithmetic ONLY (zero floating-point operations,
zero SciPy/LP solver calls, strict schema/type/key/bound pinning):
  - Fixed 9-record table pinning exact (key, t, d, s, ceil_lp) tuples.
  - Primal lower bound > B - 1: exact Gegenbauer coefficients f_k <= 0 (k > s),
    f(0) > 0, f(1) > 0, and exact Sturm sequence root count == 0 on [0, 1].
  - Dual all-degree upper bound <= B: required for all 8 rows with t in {6, 8};
    `dual: null` is permitted ONLY for the 600-cell row ("t10_d4", 10, 4, 5, 60).
    Requires strict integer K_tail >= s, endpoint weight 1/B at q = 1, exact moments == 0
    for k = 1..s, exact moments >= 0 for k = s+1..K_tail, and exact Laplace integral tail
    bound <= 1/B proving nonnegativity for ALL k >= K_tail.
"""

from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import re
import sympy as sp

CERT_PATH = Path(__file__).resolve().parent / "lp_certificates_1d.json"

# Hardcoded expected 9 non-E8 Table 1 benchmark rows: key -> (t, d, s, ceil_lp)
# (The tight E8 row (6, 8) -> 120 is certified by the Fisher bound + E8 existence.)
EXPECTED_RECORDS: dict[str, tuple[int, int, int, int]] = {
    "t6_d4": (6, 4, 3, 21),
    "t6_d5": (6, 5, 3, 37),
    "t6_d6": (6, 6, 3, 58),
    "t6_d7": (6, 7, 3, 86),
    "t8_d4": (8, 4, 4, 37),
    "t8_d5": (8, 5, 4, 75),
    "t8_d6": (8, 6, 4, 137),
    "t8_d7": (8, 7, 4, 231),
    "t10_d4": (10, 4, 5, 60),
}

SIX_HUNDRED_CELL_KEY = "t10_d4"
RATIONAL_RE = re.compile(r"^-?\d+(?:/[1-9]\d*)?$")


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def parse_strict_int(val: object, name: str) -> int:
    require(type(val) is int, f"{name} must be a strict int, got {type(val).__name__}: {val!r}")
    return val  # type: ignore[return-value]


def parse_strict_fraction(val: object, name: str) -> Fraction:
    if type(val) is int:
        return Fraction(val)
    require(
        type(val) is str and RATIONAL_RE.fullmatch(val) is not None,
        f"{name} must be an exact integer or 'p/q' rational string, got {val!r}",
    )
    return Fraction(val)  # type: ignore[arg-type]


def geg_P_poly_q(k: int, d: int) -> list[Fraction]:
    t = sp.Symbol("t")
    lam = sp.Rational(d - 2, 2)
    P = sp.Poly(sp.gegenbauer(2 * k, lam, t) / sp.gegenbauer(2 * k, lam, 1), t)
    return [Fraction(int(P.nth(2 * j).p), int(P.nth(2 * j).q)) for j in range(k + 1)]


def eval_P_exact_at_q(K_max: int, d: int, q_frac: Fraction) -> list[Fraction]:
    def a(n: int) -> Fraction:
        return Fraction(n + d - 2, 2 * n + d - 2)

    def b(n: int) -> Fraction:
        return Fraction(n, 2 * n + d - 2)

    vals = [Fraction(1)]
    if K_max >= 1:
        vals.append((d * q_frac - 1) / (d - 1))
    for k in range(1, K_max):
        n = 2 * k
        lhs = q_frac * vals[k] - (a(n) * b(n + 1) + b(n) * a(n - 1)) * vals[k] - b(n) * b(n - 1) * vals[k - 1]
        vals.append(lhs / (a(n) * a(n + 1)))
    return vals


def eval_poly_frac(coeffs: list[Fraction], q: Fraction) -> Fraction:
    res = Fraction(0)
    for c in reversed(coeffs):
        res = res * q + c
    return res


def sturm_roots_on_01(coeffs: list[Fraction]) -> int:
    p = list(coeffs)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    if len(p) <= 1:
        return 0
    dp = [p[i] * i for i in range(1, len(p))]

    def poly_rem(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
        a = list(a)
        while len(a) >= len(b):
            if a[-1] != 0:
                fac = a[-1] / b[-1]
                shift = len(a) - len(b)
                for i in range(len(b)):
                    a[shift + i] -= fac * b[i]
            a.pop()
        while len(a) > 1 and a[-1] == 0:
            a.pop()
        return a

    def make_primitive(a: list[Fraction]) -> list[Fraction]:
        if not a or all(x == 0 for x in a):
            return [Fraction(0)]
        den_lcm = 1
        for x in a:
            den_lcm = math.lcm(den_lcm, x.denominator)
        ints = [int(x * den_lcm) for x in a]
        g = 0
        for v in ints:
            g = math.gcd(g, abs(v))
        return [Fraction(v // g) for v in ints]

    seq = [make_primitive(p), make_primitive(dp)]
    while len(seq[-1]) > 1:
        r = poly_rem(seq[-2], seq[-1])
        if all(x == 0 for x in r):
            break
        seq.append(make_primitive([-x for x in r]))

    def sign_changes(x: Fraction) -> int:
        vals = [eval_poly_frac(poly, x) for poly in seq]
        signs = [1 if v > 0 else -1 for v in vals if v != 0]
        return sum(1 for i in range(len(signs) - 1) if signs[i] * signs[i + 1] < 0)

    return sign_changes(Fraction(0)) - sign_changes(Fraction(1))


def laplace_bound_q(q: Fraction, d: int, K: int) -> Fraction:
    res = Fraction(0)
    ez = Fraction(1)
    comb = 1
    q_pow = [Fraction(1)] * (K + 1)
    omq_pow = [Fraction(1)] * (K + 1)
    omq = Fraction(1) - q
    for j in range(1, K + 1):
        q_pow[j] = q_pow[j - 1] * q
        omq_pow[j] = omq_pow[j - 1] * omq
    for j in range(K + 1):
        if j > 0:
            comb = comb * (K - j + 1) // j
            ez = ez * Fraction(2 * j - 1, d - 1 + 2 * (j - 1))
        res += comb * q_pow[K - j] * omq_pow[j] * ez
    return res


def load_json_no_duplicates(raw_text: str) -> object:
    def _reject_dups(pairs: list[tuple[str, object]]) -> dict[str, object]:
        obj: dict[str, object] = {}
        for k, v in pairs:
            require(k not in obj, f"Duplicate JSON key detected: {k!r}")
            obj[k] = v
        return obj

    return json.loads(raw_text, object_pairs_hook=_reject_dups)


ENTRY_KEYS = {"t", "d", "s", "ceil_lp", "primal_f_k", "dual"}
DUAL_KEYS = {"K_tail", "endpoint_weight", "nodes_q", "weights"}


def main() -> int:
    data = load_json_no_duplicates(CERT_PATH.read_text(encoding="utf-8"))
    require(isinstance(data, dict), "Top-level certificate JSON must be an object")
    require(
        set(data.keys()) == set(EXPECTED_RECORDS.keys()),
        f"Unexpected certificate key set: got {sorted(data.keys())}",
    )

    for key, (exp_t, exp_d, exp_s, exp_B) in EXPECTED_RECORDS.items():
        entry = data[key]
        require(isinstance(entry, dict), f"Entry {key} must be a JSON object")
        require(
            set(entry.keys()) == ENTRY_KEYS,
            f"Unexpected key set in {key}: expected {sorted(ENTRY_KEYS)}, got {sorted(entry.keys())}",
        )
        t = parse_strict_int(entry.get("t"), f"{key}.t")
        d = parse_strict_int(entry.get("d"), f"{key}.d")
        s = parse_strict_int(entry.get("s"), f"{key}.s")
        B = parse_strict_int(entry.get("ceil_lp"), f"{key}.ceil_lp")
        require(
            (t, d, s, B) == (exp_t, exp_d, exp_s, exp_B),
            f"Record {key} mismatch: expected {(exp_t, exp_d, exp_s, exp_B)}, got {(t, d, s, B)}",
        )
        require(t == 2 * s, f"Strength mismatch in {key}")

        # 1. Exact primal Sturm check
        raw_fk = entry.get("primal_f_k")
        require(isinstance(raw_fk, list) and len(raw_fk) > s, f"Malformed primal_f_k in {key}")
        f_k = [parse_strict_fraction(x, f"{key}.primal_f_k[{idx}]") for idx, x in enumerate(raw_fk)]
        require(f_k[0] == 1, f"f_0 != 1 in {key}")
        for k in range(s + 1, len(f_k)):
            require(f_k[k] <= 0, f"f_{k} > 0 in {key}")
        P_polys = [geg_P_poly_q(k, d) for k in range(len(f_k))]
        f_q = [Fraction(0)] * len(f_k)
        for k, fk in enumerate(f_k):
            for j, cj in enumerate(P_polys[k]):
                f_q[j] += fk * cj
        require(eval_poly_frac(f_q, Fraction(0)) > 0, f"f(0) <= 0 in {key}")
        require(eval_poly_frac(f_q, Fraction(1)) > 0, f"f(1) <= 0 in {key}")
        require(sturm_roots_on_01(f_q) == 0, f"Sturm found roots on [0,1] in {key}")
        f1 = sum(f_k)
        require(f1 > B - 1, f"Primal f(1) <= B-1 in {key}")

        # 2. Exact all-degree dual check (mandatory for all rows except 600-cell)
        dual = entry.get("dual")
        if key == SIX_HUNDRED_CELL_KEY:
            require(dual is None, f"Unexpected dual payload for 600-cell row {key}")
            print(f"[PASS] ({t:2d}, {d}): exact 1D LP primal > {B-1} (upper bound {B} by 600-cell existence).")
        else:
            require(isinstance(dual, dict), f"Missing required dual certificate for {key}")
            require(
                set(dual.keys()) == DUAL_KEYS,
                f"Unexpected dual key set in {key}: expected {sorted(DUAL_KEYS)}, got {sorted(dual.keys())}",
            )
            K_tail = parse_strict_int(dual.get("K_tail"), f"{key}.dual.K_tail")
            require(K_tail >= s, f"K_tail ({K_tail}) must be >= s ({s}) in {key}")
            w_end = parse_strict_fraction(dual.get("endpoint_weight"), f"{key}.dual.endpoint_weight")
            require(w_end == Fraction(1, B), f"Endpoint weight != 1/B in {key}")
            raw_nodes = dual.get("nodes_q")
            raw_weights = dual.get("weights")
            require(
                isinstance(raw_nodes, list) and isinstance(raw_weights, list)
                and len(raw_nodes) == len(raw_weights) and len(raw_nodes) > 0,
                f"Malformed dual nodes/weights in {key}",
            )
            nodes_q = [parse_strict_fraction(x, f"{key}.dual.nodes_q[{idx}]") for idx, x in enumerate(raw_nodes)]
            weights = [parse_strict_fraction(x, f"{key}.dual.weights[{idx}]") for idx, x in enumerate(raw_weights)]
            require(all(Fraction(0) <= q < Fraction(1) for q in nodes_q), f"Node out of [0,1) in {key}")
            require(all(w > 0 for w in weights), f"Non-positive weight in {key}")
            require(w_end + sum(weights) == Fraction(1), f"Dual weights do not sum to 1 in {key}")
            P_nodes = [eval_P_exact_at_q(K_tail, d, q) for q in nodes_q]
            for k in range(1, K_tail + 1):
                mom = w_end + sum(w * P_nodes[idx][k] for idx, w in enumerate(weights))
                if k <= s:
                    require(mom == 0, f"Dual moment k={k} nonzero in {key}")
                else:
                    require(mom >= 0, f"Dual moment k={k} negative in {key}")
            lap_total = sum(w * laplace_bound_q(q, d, K_tail) for q, w in zip(nodes_q, weights))
            require(lap_total <= w_end, f"Laplace tail bound failed in {key}")
            print(f"[PASS] ({t:2d}, {d}): exact 1D LP primal > {B-1} & all-degree dual <= {B} (ceil = {B}).")

    print("\nALL 9/9 EXACT RATIONAL ALL-DEGREE 1D LP BENCHMARK CERTIFICATES PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
