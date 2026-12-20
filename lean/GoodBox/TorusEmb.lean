import GoodBox.TorusEmbAux

/-!
# Lemma 3.4: Bracelet embedding on the torus and fraction graphs (`GoodBox.lem_torus_emb`)

This file proves `GoodBox.lem_torus_emb : GoodBox.stmt_lem_torus_emb` (`main.tex` l.366–398)
using the bracelet edge dichotomy, `Circle` lift, and `circDist` helpers of `GoodBox/TorusEmbAux.lean`.
-/

namespace GoodBox
namespace BraceletProof

private lemma lem_torus_emb_circle (x x' : ℝ) (m M : ℕ) (hx : 2 ≤ x) (hxx' : x < x')
    (hm : 1 ≤ m) (hM : 2 ≤ M) (v : Fin M → (Fin m → Circle))
    (hv_inj : Function.Injective v)
    (hv_ind : (strongPow (openCircleGraph x) m).IsIndepSet (Set.range v)) :
    let eps : ℝ := 1 / x - 1 / x'
    let Δ₀ : ℝ := (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun r => dist (v ⟨0, by omega⟩ r) (v ⟨1, by omega⟩ r))
    (∀ n : ℕ, 1 ≤ n → Δ₀ / eps ≤ (n : ℝ) →
      Nonempty ((braceletGraph M n) →g (strongPow (openCircleGraph x') m)ᶜ)) ∧
    (∀ n : ℕ, 1 ≤ n → Δ₀ / eps < (n : ℝ) →
      Nonempty ((braceletGraph M n) →g (strongPow (closedCircleGraph x') m)ᶜ)) := by
  intro eps Δ₀
  have h0M : 0 < M := by omega
  have h1M : 1 < M := by omega
  have hx_pos : 0 < x := by linarith
  have hx'_pos : 0 < x' := by linarith
  have heps_pos : 0 < eps := sub_pos.mpr (one_div_lt_one_div_of_lt hx_pos hxx')
  have hv_dist : ∀ i j : Fin M, i ≠ j → ∃ r : Fin m, 1 / x ≤ dist (v i r) (v j r) := by
    intro i j hij
    have hne : v i ≠ v j := fun h => hij (hv_inj h)
    have hnadj := hv_ind ⟨i, rfl⟩ ⟨j, rfl⟩ hne
    by_contra hall
    apply hnadj
    refine ⟨hne, fun r => ?_⟩
    by_cases heq : v i r = v j r
    · exact Or.inl heq
    · right; exact ⟨heq, not_le.mp fun hle => hall ⟨r, hle⟩⟩
  have hlift : ∀ r : Fin m, ∃ δ : ℝ, (δ : Circle) = v ⟨1, h1M⟩ r - v ⟨0, h0M⟩ r ∧
      |δ| ≤ 1 / 2 ∧ dist (v ⟨1, h1M⟩ r - v ⟨0, h0M⟩ r) 0 = |δ| :=
    fun r => circle_exists_centered_lift (v ⟨1, h1M⟩ r - v ⟨0, h0M⟩ r)
  choose Δ hΔ_eq hΔ_half hΔ_dist using hlift
  have hΔ_le_Δ₀ : ∀ r : Fin m, |Δ r| ≤ Δ₀ := fun r => by
    have h1 : |Δ r| = dist (v ⟨0, h0M⟩ r) (v ⟨1, h1M⟩ r) := by
      rw [← hΔ_dist r, dist_zero_right, ← dist_eq_norm, dist_comm]
    rw [h1]
    exact Finset.le_sup' (f := fun s : Fin m => dist (v ⟨0, h0M⟩ s) (v ⟨1, h1M⟩ s))
      (Finset.mem_univ r)
  have hcommon : ∀ n : ℕ, 1 ≤ n →
      ∃ ψ : BraceletVert M n → (Fin m → Circle),
        ∀ u w, (braceletGraph M n).Adj u w →
          ∃ r : Fin m, 1 / x - Δ₀ / (n : ℝ) ≤ dist (ψ u r) (ψ w r) := by
    intro n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let ψ : BraceletVert M n → (Fin m → Circle)
      | .root => v ⟨0, h0M⟩
      | .even t => fun r => v ⟨0, h0M⟩ r + ((((t.1 + 1 : ℕ) : ℝ) / (n : ℝ) * Δ r : ℝ) : Circle)
      | .odd t l => fun r => v ⟨l.1 + 1, by omega⟩ r + (((t.1 : ℝ) / (n : ℝ) * Δ r : ℝ) : Circle)
    have hψ_last : ψ (.even ⟨n - 1, by omega⟩) = v ⟨1, h1M⟩ := by
      ext r
      have h1 : (((n - 1 : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ) * Δ r = Δ r := by
        have : (n - 1 : ℕ) + 1 = n := Nat.sub_add_cancel hn
        rw [this, div_self hnR.ne', one_mul]
      simp only [ψ, h1, hΔ_eq r, add_sub_cancel]
    have hΔ₀_nn : 0 ≤ Δ₀ := le_trans (abs_nonneg (Δ ⟨0, hm⟩)) (hΔ_le_Δ₀ ⟨0, hm⟩)
    have hge_unshift : ∀ i j : Fin M, i ≠ j → ∀ c : Fin m → Circle,
        ∃ r : Fin m, 1 / x - Δ₀ / (n : ℝ) ≤ dist (v i r + c r) (v j r + c r) := by
      intro i j hij c
      obtain ⟨r, hr⟩ := hv_dist i j hij
      refine ⟨r, ?_⟩
      rw [dist_add_right]
      linarith [div_nonneg hΔ₀_nn hnR.le]
    have hne_0_succ : ∀ l : Fin (M - 1), (⟨0, h0M⟩ : Fin M) ≠ ⟨l.1 + 1, by omega⟩ := fun l h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hne_0_1 : (⟨0, h0M⟩ : Fin M) ≠ ⟨1, h1M⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hshift_edge : ∀ (t : Fin n) (l : Fin (M - 1)),
        ∃ r : Fin m, 1 / x - Δ₀ / (n : ℝ) ≤ dist (ψ (.odd t l) r) (ψ (.even t) r) := by
      intro t l
      obtain ⟨r, hr⟩ := hv_dist ⟨l.1 + 1, by omega⟩ ⟨0, h0M⟩ (hne_0_succ l).symm
      refine ⟨r, ?_⟩
      have hsplit : ((((t.1 + 1 : ℕ) : ℝ) / (n : ℝ) * Δ r : ℝ) : Circle) =
          (((1 : ℝ) / (n : ℝ) * Δ r : ℝ) : Circle) + (((t.1 : ℝ) / (n : ℝ) * Δ r : ℝ) : Circle) := by
        rw [← QuotientAddGroup.mk_add]; congr 1; push_cast; ring
      have hdist_eq : dist (ψ (.odd t l) r) (ψ (.even t) r) =
          dist (v ⟨l.1 + 1, by omega⟩ r) (v ⟨0, h0M⟩ r + (((1 : ℝ) / (n : ℝ) * Δ r : ℝ) : Circle)) := by
        simp only [ψ, hsplit, ← add_assoc]
        exact dist_add_right _ _ _
      rw [hdist_eq]
      have hstep_abs : |(1 : ℝ) / (n : ℝ) * Δ r| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos (div_pos zero_lt_one hnR)]
        have hn1 : (1 : ℝ) / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) hnR.le
        calc (1 : ℝ) / (n : ℝ) * |Δ r| ≤ 1 * (1 / 2) :=
              mul_le_mul hn1 (hΔ_half r) (abs_nonneg _) zero_le_one
          _ = 1 / 2 := one_mul _
      have hstep_dist : dist (v ⟨0, h0M⟩ r + (((1 : ℝ) / (n : ℝ) * Δ r : ℝ) : Circle)) (v ⟨0, h0M⟩ r) ≤
          Δ₀ / (n : ℝ) := by
        have h1 : dist (v ⟨0, h0M⟩ r + (((1 : ℝ) / (n : ℝ) * Δ r : ℝ) : Circle)) (v ⟨0, h0M⟩ r) =
            dist (((1 : ℝ) / (n : ℝ) * Δ r : ℝ) : Circle) 0 := by
          have := dist_add_left (v ⟨0, h0M⟩ r) (((1 : ℝ) / (n : ℝ) * Δ r : ℝ) : Circle) 0
          rwa [add_zero] at this
        rw [h1, circle_dist_coe_zero_eq_abs hstep_abs, abs_mul, abs_of_pos (div_pos zero_lt_one hnR),
          one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (hΔ_le_Δ₀ r) hnR.le
      have htri := dist_triangle (v ⟨l.1 + 1, by omega⟩ r)
        (v ⟨0, h0M⟩ r + (((1 : ℝ) / (n : ℝ) * Δ r : ℝ) : Circle)) (v ⟨0, h0M⟩ r)
      linarith
    refine ⟨ψ, fun u w hadj => ?_⟩
    rcases bracelet_adj_dichotomy hn hadj with
      ⟨l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨t, l₁, l₂, hl, rfl, rfl⟩ |
      ⟨t₁, t₂, l, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨t, l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · obtain ⟨r, hr⟩ := hge_unshift ⟨0, h0M⟩ ⟨l.1 + 1, by omega⟩ (hne_0_succ l) 0
      exact ⟨r, by simpa [ψ] using hr⟩
    · obtain ⟨r, hr⟩ := hge_unshift ⟨l.1 + 1, by omega⟩ ⟨0, h0M⟩ (hne_0_succ l).symm 0
      exact ⟨r, by simpa [ψ] using hr⟩
    · rw [hψ_last]
      obtain ⟨r, hr⟩ := hge_unshift ⟨0, h0M⟩ ⟨1, h1M⟩ hne_0_1 0
      exact ⟨r, by simpa [ψ] using hr⟩
    · rw [hψ_last]
      obtain ⟨r, hr⟩ := hge_unshift ⟨1, h1M⟩ ⟨0, h0M⟩ hne_0_1.symm 0
      exact ⟨r, by simpa [ψ] using hr⟩
    · have hl' : (⟨l₁.1 + 1, by omega⟩ : Fin M) ≠ ⟨l₂.1 + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; exact hl (Fin.ext (by omega))
      exact hge_unshift ⟨l₁.1 + 1, by omega⟩ ⟨l₂.1 + 1, by omega⟩ hl' _
    · obtain ⟨r, hr⟩ := hge_unshift ⟨0, h0M⟩ ⟨l.1 + 1, by omega⟩ (hne_0_succ l)
        (fun r => ((((t₁.1 + 1 : ℕ) : ℝ) / (n : ℝ) * Δ r : ℝ) : Circle))
      exact ⟨r, by simp only [ψ, ht]; exact hr⟩
    · obtain ⟨r, hr⟩ := hge_unshift ⟨l.1 + 1, by omega⟩ ⟨0, h0M⟩ (hne_0_succ l).symm
        (fun r => ((((t₁.1 + 1 : ℕ) : ℝ) / (n : ℝ) * Δ r : ℝ) : Circle))
      exact ⟨r, by simp only [ψ, ht]; exact hr⟩
    · exact hshift_edge t l
    · obtain ⟨r, hr⟩ := hshift_edge t l
      exact ⟨r, by rwa [dist_comm]⟩
  refine ⟨fun n hn hle => ?_, fun n hn hlt => ?_⟩
  · obtain ⟨ψ, hψ⟩ := hcommon n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsub : 1 / x' ≤ 1 / x - Δ₀ / (n : ℝ) := by
      have h1 : Δ₀ ≤ (n : ℝ) * eps := (div_le_iff₀ heps_pos).mp hle
      have h2 : Δ₀ / (n : ℝ) ≤ eps := (div_le_iff₀ hnR).mpr (by linarith)
      simp only [eps] at h2; linarith
    refine ⟨⟨ψ, fun {u w} hadj => ?_⟩⟩
    obtain ⟨r, hr⟩ := hψ u w hadj
    have hr' : 1 / x' ≤ dist (ψ u r) (ψ w r) := hsub.trans hr
    have hne_r : ψ u r ≠ ψ w r := dist_pos.mp (lt_of_lt_of_le (by positivity) hr')
    refine ⟨fun h => hne_r (congrFun h r), fun ⟨_, hall⟩ => ?_⟩
    rcases hall r with heq | ⟨_, hlt'⟩
    · exact hne_r heq
    · exact not_lt_of_ge hr' hlt'
  · obtain ⟨ψ, hψ⟩ := hcommon n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsub : 1 / x' < 1 / x - Δ₀ / (n : ℝ) := by
      have h1 : Δ₀ < (n : ℝ) * eps := (div_lt_iff₀ heps_pos).mp hlt
      have h2 : Δ₀ / (n : ℝ) < eps := (div_lt_iff₀ hnR).mpr (by linarith)
      simp only [eps] at h2; linarith
    refine ⟨⟨ψ, fun {u w} hadj => ?_⟩⟩
    obtain ⟨r, hr⟩ := hψ u w hadj
    have hr' : 1 / x' < dist (ψ u r) (ψ w r) := lt_of_lt_of_le hsub hr
    have hne_r : ψ u r ≠ ψ w r := dist_pos.mp (lt_trans (by positivity) hr')
    refine ⟨fun h => hne_r (congrFun h r), fun ⟨_, hall⟩ => ?_⟩
    rcases hall r with heq | ⟨_, hle'⟩
    · exact hne_r heq
    · exact not_le_of_gt hr' hle'

private lemma lem_torus_emb_rat (a b p q m M : ℕ) (hb : 1 ≤ b) (hq : 1 ≤ q)
    (h2ba : 2 * b ≤ a) (haqpb : a * q < p * b) (hm : 1 ≤ m) (hM : 2 ≤ M)
    (v : Fin M → (Fin m → ZMod a)) (hv_inj : Function.Injective v)
    (hv_ind : (strongPow (fracGraph a b) m).IsIndepSet (Set.range v)) :
    let eps : ℝ := (b : ℝ) / (a : ℝ) - (q : ℝ) / (p : ℝ)
    let Δ₀ : ℝ := ((Finset.univ : Finset (Fin m)).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun r => circDist a (v ⟨0, by omega⟩ r) (v ⟨1, by omega⟩ r)) : ℝ) / (a : ℝ)
    ∀ n : ℕ, 1 ≤ n → Δ₀ / eps ≤ (n : ℝ) →
      Nonempty ((braceletGraph M n) →g (strongPow (fracGraph p q) m)ᶜ) := by
  intro eps Δ₀ n hn hle
  have ha_pos : 1 ≤ a := by omega
  have hp_pos : 1 ≤ p := by
    by_contra h0
    have hp0 : p = 0 := by omega
    rw [hp0, zero_mul] at haqpb
    exact Nat.not_lt_zero _ haqpb
  have : NeZero a := ⟨by omega⟩
  have : NeZero p := ⟨by omega⟩
  have h0M : 0 < M := by omega
  have h1M : 1 < M := by omega
  have hne_0_succ : ∀ l : Fin (M - 1), (⟨0, h0M⟩ : Fin M) ≠ ⟨l.1 + 1, by omega⟩ := fun l h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hne_0_1 : (⟨0, h0M⟩ : Fin M) ≠ ⟨1, h1M⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  let D₀ : ℕ := (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    (fun r => circDist a (v ⟨0, h0M⟩ r) (v ⟨1, h1M⟩ r))
  have hΔ₀_eq : Δ₀ = (D₀ : ℝ) / (a : ℝ) := by
    dsimp only [Δ₀]
    congr 1
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun r _ => ?_
      exact Nat.cast_le.mpr (Finset.le_sup' (f := fun s : Fin m => circDist a (v ⟨0, h0M⟩ s) (v ⟨1, h1M⟩ s))
        (Finset.mem_univ r))
    · obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        (fun s : Fin m => circDist a (v ⟨0, h0M⟩ s) (v ⟨1, h1M⟩ s))
      have hD : D₀ = circDist a (v ⟨0, h0M⟩ r) (v ⟨1, h1M⟩ r) := hr
      rw [hD]
      exact Finset.le_sup' (f := fun s : Fin m => (circDist a (v ⟨0, h0M⟩ s) (v ⟨1, h1M⟩ s) : ℝ))
        (Finset.mem_univ r)
  have hD₀_nat : D₀ * p + a * n * q ≤ n * p * b := by
    have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
    have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
    have heps_pos : 0 < eps := by
      simp only [eps]; rw [sub_pos, div_lt_div_iff₀ hpR haR]
      have : (a : ℝ) * (q : ℝ) < (p : ℝ) * (b : ℝ) := by exact_mod_cast haqpb
      linarith
    have h1 : (D₀ : ℝ) / (a : ℝ) ≤ (n : ℝ) * eps := by
      rw [← hΔ₀_eq]; exact (div_le_iff₀ heps_pos).mp hle
    have h2 : (D₀ : ℝ) * (p : ℝ) ≤ (n : ℝ) * ((p : ℝ) * (b : ℝ) - (a : ℝ) * (q : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right h1 (mul_pos haR hpR).le
      have hlhs : (D₀ : ℝ) / (a : ℝ) * ((a : ℝ) * (p : ℝ)) = (D₀ : ℝ) * (p : ℝ) := by
        field_simp [haR.ne']
      have hrhs : (n : ℝ) * eps * ((a : ℝ) * (p : ℝ)) =
          (n : ℝ) * ((p : ℝ) * (b : ℝ) - (a : ℝ) * (q : ℝ)) := by
        simp only [eps]; field_simp [haR.ne', hpR.ne']
      linarith
    have h3 : ((D₀ * p + a * n * q : ℕ) : ℝ) ≤ ((n * p * b : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  have hv_dist : ∀ i j : Fin M, i ≠ j → ∃ r : Fin m, b ≤ circDist a (v i r) (v j r) := by
    intro i j hij
    have hne : v i ≠ v j := fun h => hij (hv_inj h)
    have hnadj := hv_ind ⟨i, rfl⟩ ⟨j, rfl⟩ hne
    by_contra hall
    apply hnadj
    refine ⟨hne, fun r => ?_⟩
    by_cases heq : v i r = v j r
    · exact Or.inl heq
    · right; exact ⟨heq, not_le.mp fun hge => hall ⟨r, hge⟩⟩
  let δ : Fin m → ℤ := fun r =>
    if (v ⟨1, h1M⟩ r - v ⟨0, h0M⟩ r).val ≤ (v ⟨0, h0M⟩ r - v ⟨1, h1M⟩ r).val then
      ((v ⟨1, h1M⟩ r - v ⟨0, h0M⟩ r).val : ℤ)
    else -((v ⟨0, h0M⟩ r - v ⟨1, h1M⟩ r).val : ℤ)
  have hδ_mod : ∀ r : Fin m, (δ r : ZMod a) = v ⟨1, h1M⟩ r - v ⟨0, h0M⟩ r := fun r => by
    dsimp only [δ]
    split_ifs
    · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    · rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, neg_sub]
  have hδ_abs : ∀ r : Fin m, (δ r).natAbs ≤ D₀ := fun r => by
    have habs : (δ r).natAbs = circDist a (v ⟨0, h0M⟩ r) (v ⟨1, h1M⟩ r) := by
      dsimp only [δ, circDist]
      split_ifs with h
      · rw [Int.natAbs_natCast, min_eq_right h]
      · rw [Int.natAbs_neg, Int.natAbs_natCast, min_eq_left (le_of_not_ge h)]
    rw [habs]
    exact Finset.le_sup' (f := fun s : Fin m => circDist a (v ⟨0, h0M⟩ s) (v ⟨1, h1M⟩ s))
      (Finset.mem_univ r)
  let L := a * n
  let P := L * p
  let Q := L * q
  have hL_pos : 1 ≤ L := Nat.mul_pos ha_pos hn
  have : NeZero P := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have hP_eq : P = a * (n * p) := by simp only [P, L]; ring
  let hatψ : BraceletVert M n → (Fin m → ZMod P)
    | .root => fun r => (((v ⟨0, h0M⟩ r).val * (n * p) : ℕ) : ZMod P)
    | .even t => fun r =>
        (((v ⟨0, h0M⟩ r).val * (n * p) : ℕ) : ZMod P) +
          (((t.1 + 1 : ℕ) : ℤ) * (p : ℤ) * δ r : ZMod P)
    | .odd t l => fun r =>
        (((v ⟨l.1 + 1, by omega⟩ r).val * (n * p) : ℕ) : ZMod P) +
          ((t.1 : ℤ) * (p : ℤ) * δ r : ZMod P)
  have hhat_last : hatψ (.even ⟨n - 1, by omega⟩) =
      fun r => (((v ⟨1, h1M⟩ r).val * (n * p) : ℕ) : ZMod P) := by
    ext r
    simp only [hatψ]
    have hn1 : (n - 1 : ℕ) + 1 = n := Nat.sub_add_cancel hn
    rw [hn1]
    have hdvd_a : (a : ℤ) ∣ ((v ⟨0, h0M⟩ r).val : ℤ) + δ r - ((v ⟨1, h1M⟩ r).val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hδ_mod r]; ring
    have hdvd_P : (P : ℤ) ∣ (((v ⟨0, h0M⟩ r).val * (n * p) : ℕ) : ℤ) +
        (n : ℤ) * (p : ℤ) * δ r - (((v ⟨1, h1M⟩ r).val * (n * p) : ℕ) : ℤ) := by
      rcases hdvd_a with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have hP' : (P : ℤ) = (a : ℤ) * ((n : ℤ) * (p : ℤ)) := by exact_mod_cast hP_eq
      rw [hP']; push_cast; linear_combination ((n : ℤ) * (p : ℤ)) * hc
    have hzero : ((((v ⟨0, h0M⟩ r).val * (n * p) : ℕ) : ZMod P) +
        ((n : ℤ) * (p : ℤ) * δ r : ZMod P) -
        (((v ⟨1, h1M⟩ r).val * (n * p) : ℕ) : ZMod P)) = 0 := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mpr hdvd_P
      push_cast at h ⊢; simpa using h
    exact sub_eq_zero.mp hzero
  have hscale_dist : ∀ i j : Fin M, i ≠ j → ∀ c : Fin m → ZMod P,
      ∃ r : Fin m, Q ≤ circDist P
        ((((v i r).val * (n * p) : ℕ) : ZMod P) + c r)
        ((((v j r).val * (n * p) : ℕ) : ZMod P) + c r) := by
    intro i j hij c
    obtain ⟨r, hr⟩ := hv_dist i j hij
    refine ⟨r, ?_⟩
    rw [circDist_add_right]
    have hsc : circDist P
        (((v i r).val * (n * p) : ℕ) : ZMod P)
        (((v j r).val * (n * p) : ℕ) : ZMod P) =
        (n * p) * circDist a (v i r) (v j r) := by
      rw [hP_eq]; exact circDist_scale (Nat.mul_pos hn hp_pos) (v i r) (v j r)
    rw [hsc]
    have hQ : Q ≤ n * p * b := by have : Q = a * n * q := rfl; omega
    exact hQ.trans (Nat.mul_le_mul_left (n * p) hr)
  have hhat_edge : ∀ u w, (braceletGraph M n).Adj u w →
      ∃ r : Fin m, Q ≤ circDist P (hatψ u r) (hatψ w r) := by
    intro u w hadj
    have hshift : ∀ (t : Fin n) (l : Fin (M - 1)),
        ∃ r : Fin m, Q ≤ circDist P (hatψ (.odd t l) r) (hatψ (.even t) r) := by
      intro t l
      obtain ⟨r, hr⟩ := hv_dist ⟨l.1 + 1, by omega⟩ ⟨0, h0M⟩ (hne_0_succ l).symm
      refine ⟨r, ?_⟩
      have hsplit : (((t.1 + 1 : ℕ) : ℤ) * (p : ℤ) * δ r : ZMod P) =
          (((p : ℤ) * δ r : ℤ) : ZMod P) + ((t.1 : ℤ) * (p : ℤ) * δ r : ZMod P) := by
        push_cast; ring
      have h1 : circDist P (hatψ (.odd t l) r) (hatψ (.even t) r) =
          circDist P (((v ⟨l.1 + 1, by omega⟩ r).val * (n * p) : ℕ) : ZMod P)
            ((((v ⟨0, h0M⟩ r).val * (n * p) : ℕ) : ZMod P) + (((p : ℤ) * δ r : ℤ) : ZMod P)) := by
        simp only [hatψ, hsplit, ← add_assoc]
        exact circDist_add_right P _ _ _
      rw [h1]
      have htri := circDist_triangle
        (((v ⟨l.1 + 1, by omega⟩ r).val * (n * p) : ℕ) : ZMod P)
        ((((v ⟨0, h0M⟩ r).val * (n * p) : ℕ) : ZMod P) + (((p : ℤ) * δ r : ℤ) : ZMod P))
        (((v ⟨0, h0M⟩ r).val * (n * p) : ℕ) : ZMod P)
      have hsc : circDist P
          (((v ⟨l.1 + 1, by omega⟩ r).val * (n * p) : ℕ) : ZMod P)
          (((v ⟨0, h0M⟩ r).val * (n * p) : ℕ) : ZMod P) =
          (n * p) * circDist a (v ⟨l.1 + 1, by omega⟩ r) (v ⟨0, h0M⟩ r) := by
        rw [hP_eq]; exact circDist_scale (Nat.mul_pos hn hp_pos) _ _
      have hstep : circDist P
          ((((v ⟨0, h0M⟩ r).val * (n * p) : ℕ) : ZMod P) + (((p : ℤ) * δ r : ℤ) : ZMod P))
          (((v ⟨0, h0M⟩ r).val * (n * p) : ℕ) : ZMod P) ≤ D₀ * p := by
        have hsub : circDist P
            ((((v ⟨0, h0M⟩ r).val * (n * p) : ℕ) : ZMod P) + (((p : ℤ) * δ r : ℤ) : ZMod P))
            (((v ⟨0, h0M⟩ r).val * (n * p) : ℕ) : ZMod P) =
            circDist P (((p : ℤ) * δ r : ℤ) : ZMod P) 0 := by
          rw [circDist_sub_eq_zero_right, add_sub_cancel_left]
        rw [hsub]
        calc circDist P (((p : ℤ) * δ r : ℤ) : ZMod P) 0
            ≤ ((p : ℤ) * δ r).natAbs := circDist_int_le_natAbs _
          _ = p * (δ r).natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
          _ ≤ p * D₀ := Nat.mul_le_mul_left p (hδ_abs r)
          _ = D₀ * p := mul_comm _ _
      have hnb : n * p * b ≤ (n * p) * circDist a (v ⟨l.1 + 1, by omega⟩ r) (v ⟨0, h0M⟩ r) :=
        Nat.mul_le_mul_left (n * p) hr
      have hQ : Q = a * n * q := rfl
      omega
    rcases bracelet_adj_dichotomy hn hadj with
      ⟨l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨t, l₁, l₂, hl, rfl, rfl⟩ |
      ⟨t₁, t₂, l, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨t, l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · obtain ⟨r, hr⟩ := hscale_dist ⟨0, h0M⟩ ⟨l.1 + 1, by omega⟩ (hne_0_succ l) 0
      exact ⟨r, by simpa [hatψ] using hr⟩
    · obtain ⟨r, hr⟩ := hscale_dist ⟨l.1 + 1, by omega⟩ ⟨0, h0M⟩ (hne_0_succ l).symm 0
      exact ⟨r, by simpa [hatψ] using hr⟩
    · rw [hhat_last]
      obtain ⟨r, hr⟩ := hscale_dist ⟨0, h0M⟩ ⟨1, h1M⟩ hne_0_1 0
      exact ⟨r, by simpa [hatψ] using hr⟩
    · rw [hhat_last]
      obtain ⟨r, hr⟩ := hscale_dist ⟨1, h1M⟩ ⟨0, h0M⟩ hne_0_1.symm 0
      exact ⟨r, by simpa [hatψ] using hr⟩
    · have hl' : (⟨l₁.1 + 1, by omega⟩ : Fin M) ≠ ⟨l₂.1 + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; exact hl (Fin.ext (by omega))
      exact hscale_dist ⟨l₁.1 + 1, by omega⟩ ⟨l₂.1 + 1, by omega⟩ hl' _
    · obtain ⟨r, hr⟩ := hscale_dist ⟨0, h0M⟩ ⟨l.1 + 1, by omega⟩ (hne_0_succ l)
        (fun r => (((t₁.1 + 1 : ℕ) : ℤ) * (p : ℤ) * δ r : ZMod P))
      exact ⟨r, by simp only [hatψ, ht]; exact hr⟩
    · obtain ⟨r, hr⟩ := hscale_dist ⟨l.1 + 1, by omega⟩ ⟨0, h0M⟩ (hne_0_succ l).symm
        (fun r => (((t₁.1 + 1 : ℕ) : ℤ) * (p : ℤ) * δ r : ZMod P))
      exact ⟨r, by simp only [hatψ, ht]; exact hr⟩
    · exact hshift t l
    · obtain ⟨r, hr⟩ := hshift t l
      exact ⟨r, by rwa [circDist_comm]⟩
  let tildeψ : BraceletVert M n → (Fin m → ZMod p) := fun u r => (((hatψ u r).val / L : ℕ) : ZMod p)
  refine ⟨⟨tildeψ, fun {u w} hadj => ?_⟩⟩
  obtain ⟨r, hr⟩ := hhat_edge u w hadj
  have hq_le : q ≤ circDist p (tildeψ u r) (tildeψ w r) :=
    not_lt.mp fun hlt => not_lt_of_ge hr (circDist_div_lt_imp hL_pos hp_pos hq (hatψ u r) (hatψ w r) hlt)
  have hne_r : tildeψ u r ≠ tildeψ w r := fun h => by
    have : circDist p (tildeψ u r) (tildeψ w r) = 0 := by rw [h]; unfold circDist; simp
    omega
  refine ⟨fun h => hne_r (congrFun h r), fun ⟨_, hall⟩ => ?_⟩
  rcases hall r with heq | ⟨_, hlt⟩
  · exact hne_r heq
  · exact not_lt_of_ge hq_le hlt

end BraceletProof

open BraceletProof

/-- **Lemma 3.4** (`lem:torus-emb`): bracelet embedding by shifts on `𝕋^m` into open circle graphs,
closed circle graphs, and finite fraction graphs. -/
theorem lem_torus_emb : stmt_lem_torus_emb :=
  ⟨lem_torus_emb_circle, lem_torus_emb_rat⟩

end GoodBox
