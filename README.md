# Lean 4 formalization of "Higher-arity good-box expansions, strict right-monotonicity on circle and fraction graphs, and perturbed P₀-lattices for Shannon capacity"

**License:** Apache-2.0 (see `LICENSE`).

This folder contains a self-contained Lean 4 formalization of all twenty-one numbered theorems, lemmas,
propositions, and corollaries of the paper above (Tejasvi Singh Tomar, 2026; Zenodo 10.5281/zenodo.25447052,
concept 10.5281/zenodo.25447051; aiXiv 2612.07814; Hexagon 2612.04819), using **no extra axiom** and
**no external named premise** — every proof depends only on the standard Lean axioms `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorry`, no `axiom`, and no `native_decide`. The formalized
results are:
- **Section 2 (higher-arity good-box expansions and doubly-exponential improvement over Zhu):**
  Lemma 2.2 (expansion composition), Proposition 2.3 (explicit `1 → (t + 2)` expansion `ψ_{m,t}` for all `t ≥ 2`
  and `m ≥ 1`), Theorem 2.4 (goodness of `B(n^{d_n})`, capacity and multicolor homomorphism Ramsey bounds,
  strict improvement `d_n < r_n` for `n = 7` and `n ≥ 9`, elementary constant-fraction reduction
  `d_n ≤ (1 − 692/117507) r_n` for `n ≥ 26`, and the general Abel-summation policy certificate of part (4)), and
  Corollary 2.5 (doubly-exponential gain `e(d)/e(r) > 2^{r − d}` and `> 2^{r_n / 170}` for `n ≥ 26`);
- **Section 3 (bracelet lifting and strict monotonicity from the right on circle and fraction graphs):**
  Lemma 3.2 (bracelet lifting from binary good boxes to `B_{M, n_i}` for every `M ≥ 2`), Lemma 3.4 (bracelet
  embedding by shifts on `𝕋^m` into open circle, closed circle, and finite fraction graphs), Theorem 3.5
  (finite-power strict increase on `E_x^o`, `E_{p/q}`, and `E_x^c`), Corollary 3.6 (strict right-monotonicity at
  every point where `Θ` is attained at a finite power, including all integers `k ≥ 2` and `5/2`), Corollary 3.7
  (constancy-interval dichotomy), Corollary 3.8 (non-attainment for closed circle graphs `E_x^c` for all `x > 2`,
  sharp at `x = 2`), and Proposition 3.9 (factor-of-5 cyclic-subgroup sharpening near `C_5`);
- **Section 4 (`k`-ary good boxes and super-polynomial dimension reduction at all integers `k ≥ 2`):**
  Lemma 4.2 (`k`-good box to strong product of `E_{(kn_i+1)/n_i}`), Lemma 4.3 (downward closure), Proposition 4.5
  (explicit `k`-ary `(m; m + k − 1, km)`-expansion), and Theorem 4.6 (dimension `d_n^{(k)} = F_k(⌈(n−1)/(k−1)⌉)`
  and both explicit two-sided bounds on `log F_k(m)`);
- **Section 5 (resolution of the Buys–Polak–Zuiddam `P_0`-matrix perturbation conjectures):**
  Lemma 5.1 (`P_0`-matrix lattice criterion for subgroup capacity), Theorem 5.2 (5-parameter family: exact
  `det(B') = p'`, `A' B' = p' I_d`, closed-form formulas for all `2^d` principal minors of `X'`, `λ_∞(L(A')) = q'`,
  and `α_grp(E_{p'/q'}^{\boxtimes d}) ≥ p'`), and Corollary 5.3 (both BPZ perturbation conjectures for all `d ≥ 3`
  and `ℓ ≥ 1`);
- **Section 6 (Thue–Morse subgroup capacity threshold below `5/2`):**
  Lemma 6.1 (lexicographic extremality of `U_k` among anti-periodic bi-infinite binary words), Theorem 6.2
  (exact order `2^{2^k} + 1` and `L_∞` minimum distance `T_k + 1` of the doubling-orbit cyclic subgroup `G_{2^k}`,
  plus strict monotonicity `λ_k ↑ τ_TM`), and Corollary 6.3 (`α_grp > 2^{2^k}` and `Θ_grp > 2` for every
  rational `p/q > 1/τ_TM`).

Not formalized are the numerical evaluations of the finite `M = 400` and `M = 3000` Abel-summation policies and
`121 ≤ n ≤ 500` DP table in Theorem 2.4(4) (checked in the paper's exact-rational Python ancillary script; the
general Abel-summation certificate itself is formalized), the right-continuity extraction remark citing [dBBZ24]
at the end of Corollary 3.6, the remarks (Remarks 2.6, 3.3, 6.4), the tables, and inline numerical examples. The
full inventory is **`FORMALIZATION.md`**.

## Layout
- `lean/GoodBox/Spec.lean`, `Spec2.lean`: definitions and the statements `stmt_*` (no proofs).
- `lean/GoodBox/ZhuComp.lean`, `ZhuExp.lean`, `ZhuRec.lean`, `ZhuMain.lean`, `ZhuExcess.lean`: Section 2
  (Lemma 2.2, Proposition 2.3, Theorem 2.4, Corollary 2.5).
- `lean/GoodBox/BraceletLift.lean`, `TorusEmbAux.lean`, `TorusEmb.lean`, `C5Line.lean`, `CircleCover.lean`,
  `FinitePower.lean`, `CircleCors.lean`: Section 3 (Lemmas 3.2 and 3.4, Theorem 3.5, Corollaries 3.6–3.8,
  Proposition 3.9).
- `lean/GoodBox/KaryLink.lean`, `KaryExp.lean`, `KaryBounds.lean`, `KaryMain.lean`: Section 4 (Lemmas 4.2 and
  4.3, Proposition 4.5, Theorem 4.6).
- `lean/GoodBox/BPZIndex.lean`, `BPZCrit.lean`, `BPZPoly.lean`, `BPZInv.lean`, `BPZMinors.lean`, `BPZMain.lean`:
  Section 5 (Lemma 5.1, Theorem 5.2, Corollary 5.3).
- `lean/GoodBox/TMBasic.lean`, `TMLex.lean`, `TMLam.lean`, `TMReal.lean`, `TMGroup.lean`: Section 6 (Lemma 6.1,
  Theorem 6.2, Corollary 6.3).
- `lean/GoodBox/Main.lean` (imported by root `lean/GoodBox.lean`): assembles all twenty-one theorems.
- `lean/audit/AxiomsGoodBox.lean`: `#print axioms` and identity `example` checks for all twenty-one theorems.

## Build and verify
- Toolchain: Lean 4 v4.35.0 and Mathlib v4.35.0 (`lean/lean-toolchain`, `lean/lake-manifest.json`).
- Build: `cd lean && lake exe cache get && lake build`.
- Verify: `lake env lean audit/AxiomsGoodBox.lean` (prints the axioms of each theorem).
- How this release was checked: every module was compiled from source with `lean` in dependency order
  (same toolchain, options, and pinned Mathlib), and `audit/AxiomsGoodBox.lean` was run; `lake` itself was not
  run in that check.
- Checksums: `sha256sum -c SHA256SUMS`.
