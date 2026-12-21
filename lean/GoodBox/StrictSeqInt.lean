import GoodBox.Spec4
import GoodBox.ArcFoldCover

/-!
# Corollary 3.6, decreasing rational sequences: the integer clause without [dBBZ24], and the `5/2` clause from
# right-continuity at `5/2`

* `cor_strict_seq_int : stmt_cor_strict_seq_int`. Fix an integer `k ≥ 2` and write `Θ(q) = Θ(E_q)`.
  - `Θ(k) = k` (`shannonCap_fracGraph_int`).
  - `Θ(k) < Θ(q)` for rational `q > k` (Corollary 3.6, `cor_strict_attained_of`).
  - `Θ(q) ≤ q` (`ArcFold.shannonCap_fracGraph_rat_le`).

  So `0 < Θ(q) − Θ(k) ≤ q − k`, which is right-continuity of `Θ` at `k`. The sequence is then extracted by
  `exists_strictAnti_seq_of_rightCont`.
* `cor_strict_seq_52 : stmt_cor_strict_seq_52`. Strict right-increase at `5/2` comes from Corollary 3.6 and
  `Θ(E_{5/2}) = √5`. Right-continuity at `5/2` is the hypothesis.
-/

namespace GoodBox
namespace StrictSeqInt

open StrictSeqProof

/-- `Θ(E_q)` for rational `q`. -/
noncomputable def thetaQ (q : ℚ) : ℝ := shannonCap (fracGraph q.num.toNat q.den)

end StrictSeqInt

open StrictSeqProof StrictSeqInt

/-- **Corollary 3.6, decreasing sequence, integer clause**, with right-continuity at `k` proved from
`k ≤ Θ(E_q) ≤ q`. -/
theorem cor_strict_seq_int : stmt_cor_strict_seq_int := by
  intro k hk
  have hStr : stmt_cor_strict_attained :=
    cor_strict_attained_of
      (thm_finite_power_of lem_bracelet_lift lem_torus_emb)
      (thm_zhu_main_of lem_kary_link lem_kary_down)
  have hk_q : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hΘk : thetaQ (k : ℚ) = (k : ℝ) := by
    unfold thetaQ
    have hnum : ((k : ℚ)).num.toNat = k := by simp
    have hden : ((k : ℚ)).den = 1 := by simp
    rw [hnum, hden]
    exact shannonCap_fracGraph_int hk
  have hgt : ∀ q : ℚ, (k : ℚ) < q → thetaQ (k : ℚ) < thetaQ q := by
    intro q hkq
    have hq2 : (2 : ℚ) ≤ q := hk_q.trans hkq.le
    rw [hΘk]
    obtain ⟨hp, hq_pos, hcast⟩ := rat_ge_two_num_den hq2
    have hlt_r : (k : ℝ) < (q.num.toNat : ℝ) / (q.den : ℝ) := by
      rw [← hcast]
      exact_mod_cast hkq
    exact hStr.2.1 k q.num.toNat q.den hk hp hq_pos hlt_r
  have hrc : ∀ ε > 0, ∃ δ : ℚ, 0 < δ ∧ ∀ q : ℚ, (k : ℚ) < q → q < (k : ℚ) + δ →
      |thetaQ q - thetaQ (k : ℚ)| < ε := by
    intro ε hε
    obtain ⟨δ, hδ0, hδε⟩ := exists_rat_btwn hε
    refine ⟨δ, by exact_mod_cast hδ0, fun q hkq hqδ => ?_⟩
    have hlow := hgt q hkq
    have hup : thetaQ q ≤ (q : ℝ) := ArcFold.shannonCap_fracGraph_rat_le (hk_q.trans hkq.le)
    have hqδ' : (q : ℝ) < (k : ℝ) + δ := by exact_mod_cast hqδ
    rw [abs_of_pos (sub_pos.mpr hlow), hΘk]
    rw [hΘk] at hlow
    linarith
  have hres := exists_strictAnti_seq_of_rightCont hrc hgt
  simpa only [Rat.cast_natCast, thetaQ] using hres

/-- **Corollary 3.6, decreasing sequence, clause for `5/2`**, from right-continuity of `q ↦ Θ(E_q)` at `5/2`. -/
theorem cor_strict_seq_52 : stmt_cor_strict_seq_52 := by
  intro hrc52
  have hStr : stmt_cor_strict_attained :=
    cor_strict_attained_of
      (thm_finite_power_of lem_bracelet_lift lem_torus_emb)
      (thm_zhu_main_of lem_kary_link lem_kary_down)
  have h52_q : (2 : ℚ) ≤ (5 : ℚ) / 2 := by norm_num
  have hΘ52 : thetaQ ((5 : ℚ) / 2) = shannonCap (fracGraph 5 2) := by
    unfold thetaQ
    have hnum : ((5 : ℚ) / 2).num.toNat = 5 := by norm_num
    have hden : ((5 : ℚ) / 2).den = 2 := by norm_num
    rw [hnum, hden]
  have hgt : ∀ q : ℚ, (5 : ℚ) / 2 < q → thetaQ ((5 : ℚ) / 2) < thetaQ q := by
    intro q h5q
    have hq2 : (2 : ℚ) ≤ q := h52_q.trans h5q.le
    rw [hΘ52, shannonCap_fracGraph_5_2]
    obtain ⟨hp, hq_pos, hcast⟩ := rat_ge_two_num_den hq2
    have hlt_r : (5 : ℝ) / 2 < (q.num.toNat : ℝ) / (q.den : ℝ) := by
      rw [← hcast]
      have h1 : (((5 : ℚ) / 2 : ℚ) : ℝ) < (q : ℝ) := Rat.cast_lt.mpr h5q
      simpa only [Rat.cast_div, Rat.cast_ofNat] using h1
    exact hStr.2.2 q.num.toNat q.den hp hq_pos hlt_r
  have hrc : ∀ ε > 0, ∃ δ : ℚ, 0 < δ ∧ ∀ q : ℚ, (5 : ℚ) / 2 < q → q < (5 : ℚ) / 2 + δ →
      |thetaQ q - thetaQ ((5 : ℚ) / 2)| < ε := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hrc52 ε hε
    refine ⟨δ, hδ, fun q h1 h2 => ?_⟩
    rw [hΘ52]
    exact h q h1 h2
  have hres := exists_strictAnti_seq_of_rightCont hrc hgt
  simpa only [Rat.cast_div, Rat.cast_ofNat, thetaQ] using hres

end GoodBox
