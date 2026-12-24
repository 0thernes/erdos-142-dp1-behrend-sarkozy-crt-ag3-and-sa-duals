# Curvature-Sound DP1 Behrend Bounds, Zero-Mathlib Interval-Moment CRT Sárközy Amplification, AG(3,p) Non-Isomorphism & Two-Apex Cones, and Sherali–Adams vs. Lasserre-1 Barriers

**Archive ID:** `0TH-2026-106` (Results `R365`–`R368`)  
**Author:** Alexander Stephen Donahue ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)), Independent Researcher, Spokane, WA, USA  
**Verification Stack:** Zero-Mathlib Lean `v4.36.0` (`autoImplicit = false`, `warningAsError = true`, `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms) + `leanchecker --fresh` + AST zero-float, zero-`ast.Div` exact rational Python oracle (`scripts/verify_wave8_crowns.py`)  
**Status:** Not peer reviewed. Grand open problems (Erdős Problem #142, exact Behrend constant $C_2$, Furstenberg–Sárközy power-saving conjecture, exact $\mathrm{AG}(3, p)$ maxima for $p \ge 7$) remain explicitly **OPEN WORLDWIDE**.

---

## Four Zero-Overlap Machine-Checked Pillars (`R365`–`R368`)

1. **Pillar 1 (`R365` / `M09` — Curvature-Sound DP1 Drop-Affine Behrend Crown Takeover):**
   - Files: `Wave8Crowns/DropAffineCertData.lean`, `Wave8Crowns/DropAffineDP1Behrend.lean`
   - Replaces $240{,}000$-bin piecewise-constant `DP0` grids with a $530\times$ smaller $453$-knot curvature-sound `DP1` certification ($K=320$, $K_{\text{aux}}=640$) checked in pure kernel (`0 native_decide`), certifying
     $$\lambda_{\mathrm{cert}} = \frac{5605769}{10^7} = 0.5605769 \implies C_2 < 2.584595^\star < 2.584613^\star < C_2([\mathrm{Cir2026}]) < 2.585685^\star\,([\mathrm{SB2026}]).$$
   - Proves over exact `QRat` (zero `Real.exp`): quadratic secant and trapezoidal curvature bounds, notch hyperbola tangent dominance, exact PWL midpoint Riemann sum identity, convexity and positivity of the rational drop-state potential, and Behrend Euclidean-sphere 3-AP-free extraction.
2. **Pillar 2 (`R366` / `M30` — Zero-Mathlib End-to-End Interval-Moment CRT Sárközy Amplification):**
   - File: `Wave8Crowns/SarkozyIntervalMomentCRT.lean`
   - Complete zero-Mathlib Lean 4.36.0 formalization of Naslund's Interval-Moment CRT amplification framework (`reverse_rank_sqdiff_free`, `ordered_interval_round_to_rank`, `crt_glue_ranked` with additive heights $h_1 + h_2 - 1$, `ranked_square_concat`, `ranked_word_power`, `paley_chain_free_digit_lift`, `amplify_to_every_N`, pure-`Nat` exponential-over-polynomial domination `exp_beats_poly_nat`, and `interval_moment_crt_theorem`).
   - Pure-kernel verification (`0 native_decide`) of all 6 Paley prime chains ($p \in \{3, 7, 11, 31, 59, 103\}$), the 32-leaf depth-4 binary first-return ordered-interval dictionary ($193$ exact 2-adic edges, $\alpha = 75336/100000 = 0.75336 > 0.7531$ and $> 0.7528$), and the 9-component $0.7580765968129^\star$ rational budget surplus.
3. **Pillar 3 (`R367` / `M17` — All-Prime Rédei/Two-Apex Cones & Pure-Kernel $\mathrm{AG}(3, p)$ Witnesses):**
   - Files: `Wave8Crowns/AG3WitnessData.lean`, `Wave8Crowns/AG3EllipticAndTwoApexCones.lean`
   - Zero-Mathlib universal all-odd-prime quadratic non-residue multiplication law (`qnr_mul_qnr_is_qr`) and Rédei Projective Triangle blocking theorem ($|T| = 3(p+1)/2$, `redei_projective_triangle_blocks_all_lines`), plus universal all-prime Single-Apex 2-Blocker Cone and Two-Apex Disjoint Cone blocking theorems (`single_cone_of_2blocker_blocks_all_affine_lines`, `two_apex_cone_blocks_all_affine_lines`).
   - Pure-kernel (`0 native_decide`) proof that `Elliptic(8)` ($|A|=228$) and `Torus(1,2,-1)` ($|A|=228$) in $\mathrm{AG}(3, 7)$ both block all $2{,}793$ affine lines yet are **non-isomorphic under the full affine group $\mathrm{AGL}(3, 7)$** (`ag3_7_elliptic_nonisomorphic_torus_agl37`: every affine plane meets `Elliptic(8)` in $\ge 26$ points whereas $z=0$ meets `Torus(1,2,-1)` in $18$ points).
   - Pure-kernel orbit-verified $\mathrm{AG}(3, 11) = 1{,}020$ (`QuadScale × S_3`, matching `go6602`), $\mathrm{AG}(3, 13) = 1{,}744$ (`Idx6Scale × Cyc3`), and $\mathrm{PG}(2, 13)$ non-trivial $38$-point 2-fold blocking set ($38 < 3 \cdot 13 = 39$, lifting to a $1{,}740$-point cone).
4. **Pillar 4 (`R368` / `B23` — All-$k$, All-Prime Sherali–Adams vs. Lasserre-1 Hierarchy & Barrier):**
   - File: `Wave8Crowns/SheraliAdamsLasserreHierarchyFp.lean`
   - Exact primal and dual values on every $2$-$(N, k, \lambda)$ design: $\mathrm{SA}_1 = \frac{k-1}{k}N$, $\mathrm{SA}_2 = \frac{(k-1)^2}{k^2-k+1}N$, and $\mathrm{Lasserre}_1 = \frac{k-2}{k-1}N + \frac{1}{k-1}$ (with exact Cauchy–Schwarz SOS PSD moment matrix).
   - Universal numerator-1 gap identity $\frac{(k-1)^2}{k^2-k+1} - \frac{k-2}{k-1} = \frac{1}{(k-1)(k^2-k+1)}$, strict three-level separation $\mathrm{Lasserre}_1 < \mathrm{SA}_2 < \mathrm{SA}_1 \iff N > k^2 - k + 1$ (exact threshold equality on the Fano plane $N=7, k=3$ and reversal at $N=6$), constant-density integrality-gap barrier, explicit $\mathbb{F}_3^2, \mathbb{F}_5^2, \mathbb{F}_7^2$ chains, and all-prime $p \ge 5$ $\mathbb{F}_p^2$ $(p-1)$-AP strict gap.

---

## Independent Verification & Replay

```bash
# 1. Clean Lean 4.36.0 build (zero Mathlib, warningAsError = true)
lake build

# 2. Independent kernel replay from scratch
lake env leanchecker --fresh Wave8Crowns

# 3. Static source scan, 66/66 #print axioms audit, and live negative Lean tamper test
python3 scripts/audit_lean_suite.py

# 4. Independent AST zero-float, zero-ast.Div exact rational oracle (brute-force checks all 2,793 + 16,093 + 30,927 AG(3,p) lines!)
python3 scripts/verify_wave8_crowns.py

# 5. SHA-256 integrity manifest check
sha256sum -c CHECKSUMS.sha256
```

## Axiom Audit Summary (`VerifyAxioms.lean`)

All `66 / 66` audited declarations in `VerifyAxioms.lean` (verbatim output committed in [`audit_artifacts/verify_axioms_output.txt`](audit_artifacts/verify_axioms_output.txt)) depend strictly on a subset of Lean 4's standard foundational axioms `{propext, Classical.choice, Quot.sound}` — with **zero** `sorryAx`, **zero** `Lean.ofReduceBool`, **zero** `Lean.trustCompiler`, and **zero** custom axioms. See [`CLAIMS.md`](CLAIMS.md) and [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md) for the complete claim-by-claim fidelity table and honest verification boundaries.

## Licenses

- Lean 4 source code, Python scripts, and CI workflows: `Apache-2.0` (see [`LICENSE`](LICENSE)).
- Monograph (`paper/`), frozen PDF (`dist/`), and documentation (`README.md`, `CLAIMS.md`, `STATEMENT_FIDELITY.md`): `CC-BY-4.0`.
