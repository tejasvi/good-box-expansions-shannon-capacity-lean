import GoodBox.Spec3

/-!
# Lean statements: Corollary 3.6, decreasing rational sequences, with right-continuity at the integers proved
# (no proofs)

Paper: "Higher-arity good-box expansions, strict right-monotonicity on circle and fraction graphs, and
perturbed P_0-lattices for Shannon capacity" (Tejasvi Singh Tomar, 2026; Zenodo 10.5281/zenodo.25447052),
Corollary 3.6, decreasing sequence.

`stmt_cor_strict_seq` (`GoodBox/Spec3.lean`) takes right-continuity of `q ↦ Θ(E_q)` on `ℚ_{≥ 2}`, cited from
[dBBZ24, Theorem 3.7], as a hypothesis. At an integer `k ≥ 2` the right-continuity is elementary: for rational `q > k`,
`k ≤ Θ(E_q) ≤ q`. Accordingly:

* `stmt_cor_strict_seq_int`: the clause for every integer `k ≥ 2`, with no hypothesis;
* `stmt_cor_strict_seq_52`: the clause for `5/2`, assuming right-continuity of `q ↦ Θ(E_q)` at `5/2` only.

As in `stmt_cor_strict_seq`, `Θ(E_q)` for rational `q ≥ 2` is `shannonCap (fracGraph q.num.toNat q.den)`, and
`E_{5/2} = fracGraph 5 2`.
-/

namespace GoodBox

/-- **Corollary 3.6, decreasing sequence, integer clause**, without the right-continuity hypothesis: for
every integer `k ≥ 2` there exists a strictly decreasing rational sequence `r_j ↘ k` along which `Θ(E_{r_j})` is
strictly decreasing. -/
def stmt_cor_strict_seq_int : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ r : ℕ → ℚ, StrictAnti r ∧ (∀ j, (k : ℚ) < r j) ∧
    Filter.Tendsto (fun j => (r j : ℝ)) Filter.atTop (nhds (k : ℝ)) ∧
    StrictAnti (fun j => shannonCap (fracGraph (r j).num.toNat (r j).den))

/-- **Corollary 3.6, decreasing sequence, clause for `5/2`**, assuming right-continuity of
`q ↦ Θ(E_q)` at `5/2` only: there exists a strictly decreasing rational sequence `r_j ↘ 5/2` along which `Θ(E_{r_j})`
is strictly decreasing. -/
def stmt_cor_strict_seq_52 : Prop :=
  (∀ ε > 0, ∃ δ : ℚ, 0 < δ ∧ ∀ q : ℚ, (5 : ℚ) / 2 < q → q < 5 / 2 + δ →
      |shannonCap (fracGraph q.num.toNat q.den) - shannonCap (fracGraph 5 2)| < ε) →
    ∃ r : ℕ → ℚ, StrictAnti r ∧ (∀ j, (5 : ℚ) / 2 < r j) ∧
      Filter.Tendsto (fun j => (r j : ℝ)) Filter.atTop (nhds ((5 : ℝ) / 2)) ∧
      StrictAnti (fun j => shannonCap (fracGraph (r j).num.toNat (r j).den))

end GoodBox
