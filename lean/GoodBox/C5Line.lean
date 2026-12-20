import GoodBox.TorusEmb

/-!
# Proposition 3.9: `C_5`-line sharpening (`GoodBox.prop_c5_line_of`)

This file proves `GoodBox.prop_c5_line_of : GoodBox.stmt_lem_bracelet_lift → GoodBox.stmt_prop_c5_line`
(`main.tex` l.445–455): for every `n ≥ 1`, `σ(s) = (s * n, 2 * s * n)` on `ZMod (5n + 1)` gives a
graph homomorphism `C_{5n+1}^4 →g (E_{(5n+1)/(2n)}^{\boxtimes 2})ᶜ`, hence from `B_{5, n}`,
yielding `5^D + 1 ≤ α(E_{(5n+1)/(2n)}^{\boxtimes 2D})` and `√5 < (5^D + 1)^{1/(2D)} ≤ Θ(E_{(5n+1)/(2n)})`
for every binary good box `B(n^D)`.
-/

namespace GoodBox
namespace BraceletProof

lemma c5_line_hom {n : ℕ} (hn : 1 ≤ n) :
    Nonempty ((cyclePow4 (5 * n + 1)) →g (strongPow (fracGraph (5 * n + 1) (2 * n)) 2)ᶜ) := by
  set p := 5 * n + 1
  set q := 2 * n
  have : NeZero p := ⟨Nat.succ_ne_zero _⟩
  let σ : ZMod p → (Fin 2 → ZMod p) := fun s idx =>
    if idx.1 = 0 then s * (n : ZMod p) else s * ((2 * n : ℕ) : ZMod p)
  have hval_ge : ∀ d : ℕ, 1 ≤ d → d ≤ 4 →
      q ≤ circDist p ((d : ZMod p) * (n : ZMod p)) 0 ∨
      q ≤ circDist p ((d : ZMod p) * ((2 * n : ℕ) : ZMod p)) 0 := by
    intro d hd1 hd4
    have hcirc_nat : ∀ k : ℕ, k < p → circDist p (k : ZMod p) 0 = min k (p - k) := fun k hk => by
      unfold circDist
      rw [sub_zero, zero_sub, ZMod.val_natCast_of_lt hk]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hneg : -(k : ZMod p) = ((p - k : ℕ) : ZMod p) := by
          have hsum : (k : ZMod p) + ((p - k : ℕ) : ZMod p) = 0 := by
            rw [← Nat.cast_add, Nat.add_sub_of_le hk.le]; exact ZMod.natCast_self p
          exact eq_of_sub_eq_zero (by linear_combination -hsum)
        rw [hneg, ZMod.val_natCast_of_lt (by omega)]
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · right
      have heq : ((1 : ℕ) : ZMod p) * ((2 * n : ℕ) : ZMod p) = ((2 * n : ℕ) : ZMod p) := by simp
      rw [heq, hcirc_nat (2 * n) (by omega)]; omega
    · left
      have heq : ((2 : ℕ) : ZMod p) * (n : ZMod p) = ((2 * n : ℕ) : ZMod p) := by push_cast; ring
      rw [heq, hcirc_nat (2 * n) (by omega)]; omega
    · left
      have heq : ((3 : ℕ) : ZMod p) * (n : ZMod p) = ((3 * n : ℕ) : ZMod p) := by push_cast; ring
      rw [heq, hcirc_nat (3 * n) (by omega)]; omega
    · right
      have heq : ((4 : ℕ) : ZMod p) * ((2 * n : ℕ) : ZMod p) = ((3 * n - 1 : ℕ) : ZMod p) := by
        have hnat : 4 * (2 * n) = p + (3 * n - 1) := by omega
        have hcast : ((4 * (2 * n) : ℕ) : ZMod p) = (((p + (3 * n - 1) : ℕ) : ZMod p)) := by
          rw [hnat]
        push_cast at hcast
        simpa [ZMod.natCast_self] using hcast
      rw [heq, hcirc_nat (3 * n - 1) (by omega)]; omega
  refine ⟨⟨σ, fun {s₁ s₂} hadj => ?_⟩⟩
  rcases hadj with ⟨hne, hle4⟩
  set d := circDist p s₁ s₂
  have hd1 : 1 ≤ d := by
    by_contra h0
    have hd0 : min (s₁ - s₂).val (s₂ - s₁).val = 0 := by change d = 0; omega
    rcases le_total (s₁ - s₂).val (s₂ - s₁).val with h | h
    · rw [min_eq_left h] at hd0
      exact hne (sub_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (s₁ - s₂), hd0]; simp))
    · rw [min_eq_right h] at hd0
      exact hne (sub_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (s₂ - s₁), hd0]; simp)).symm
  have hdiff : s₁ - s₂ = (d : ZMod p) ∨ s₁ - s₂ = -(d : ZMod p) := by
    unfold circDist at *
    rcases le_total (s₁ - s₂).val (s₂ - s₁).val with h | h
    · left; have : d = (s₁ - s₂).val := min_eq_left h; rw [this, ZMod.natCast_zmod_val]
    · right; have : d = (s₂ - s₁).val := min_eq_right h
      rw [this, ZMod.natCast_zmod_val, neg_sub]
  have hcirc_coord : ∀ c : ZMod p,
      circDist p (s₁ * c) (s₂ * c) = circDist p ((d : ZMod p) * c) 0 := fun c => by
    rw [circDist_sub_eq_zero_right, ← sub_mul]
    rcases hdiff with h | h
    · rw [h]
    · rw [h, neg_mul, circDist_neg_left]
  have hex : ∃ idx : Fin 2, q ≤ circDist p (σ s₁ idx) (σ s₂ idx) := by
    rcases hval_ge d hd1 hle4 with h0 | h1
    · refine ⟨⟨0, by omega⟩, ?_⟩; simp only [σ, ↓reduceIte]; rwa [hcirc_coord]
    · refine ⟨⟨1, by omega⟩, ?_⟩; simp only [σ, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]; rwa [hcirc_coord]
  obtain ⟨idx, hidx⟩ := hex
  have hne_idx : σ s₁ idx ≠ σ s₂ idx := fun h => by
    have : circDist p (σ s₁ idx) (σ s₂ idx) = 0 := by rw [h]; unfold circDist; simp
    omega
  refine ⟨fun h => hne_idx (congrFun h idx), fun ⟨_, hall⟩ => ?_⟩
  rcases hall idx with heq | ⟨_, hlt⟩
  · exact hne_idx heq
  · exact not_lt_of_ge hidx hlt

lemma bracelet5_to_cyclePow4 {n : ℕ} (hn : 1 ≤ n) :
    Nonempty ((braceletGraph 5 n) →g (cyclePow4 (5 * n + 1))) := by
  set p := 5 * n + 1
  have : NeZero p := ⟨Nat.succ_ne_zero _⟩
  let ηN : BraceletVert 5 n → ℕ
    | .root => 0
    | .even t => 5 * (t.1 + 1)
    | .odd t l => 5 * t.1 + l.1 + 1
  have hηN_lt : ∀ u : BraceletVert 5 n, ηN u < p := fun u => by
    cases u with
    | root => simp [ηN, p]
    | even t => simp only [ηN, p]; omega
    | odd t l => simp only [ηN, p]; omega
  let η : BraceletVert 5 n → ZMod p := fun u => (ηN u : ZMod p)
  have hη_inj : Function.Injective η := by
    intro u w h
    have hval : ηN u = ηN w := by
      have h1 := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (hηN_lt u), ZMod.val_natCast_of_lt (hηN_lt w)] at h1
    cases u with
    | root =>
      cases w with
      | root => rfl
      | even t => simp [ηN] at hval
      | odd t l => simp [ηN] at hval
    | even t₁ =>
      cases w with
      | root => simp [ηN] at hval
      | even t₂ => simp only [ηN] at hval; exact congrArg BraceletVert.even (Fin.ext (by omega))
      | odd t₂ l₂ => simp only [ηN] at hval; omega
    | odd t₁ l₁ =>
      cases w with
      | root => simp [ηN] at hval
      | even t₂ => simp only [ηN] at hval; omega
      | odd t₂ l₂ =>
        simp only [ηN] at hval
        have ht : t₁ = t₂ := Fin.ext (by omega)
        have hl : l₁ = l₂ := Fin.ext (by omega)
        rw [ht, hl]
  have hdist_le : ∀ a b : ℕ,
      Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ 4 → circDist p (a : ZMod p) (b : ZMod p) ≤ 4 := by
    intro a b habs
    have heq : (a : ZMod p) - (b : ZMod p) = (((a : ℤ) - (b : ℤ) : ℤ) : ZMod p) := by simp
    rw [circDist_sub_eq_zero_right, heq]
    exact (circDist_int_le_natAbs _).trans habs
  refine ⟨⟨η, fun {u w} hadj => ?_⟩⟩
  refine ⟨fun h => hadj.ne (hη_inj h), ?_⟩
  rcases bracelet_adj_dichotomy hn hadj with
    ⟨l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨t, l₁, l₂, _, rfl, rfl⟩ |
    ⟨t₁, t₂, l, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨t, l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hdist_le _ _ (by dsimp only [ηN]; omega)
  · exact hdist_le _ _ (by dsimp only [ηN]; omega)
  · rw [circDist_comm, circDist_sub_eq_zero_right]
    have heq : η (.even ⟨n - 1, by omega⟩) - η .root = ((-1 : ℤ) : ZMod p) := by
      have h1 : ηN (.even ⟨n - 1, by omega⟩) = 5 * n := by dsimp only [ηN]; omega
      simp only [η, h1, ηN, Nat.cast_zero, sub_zero, Int.cast_neg, Int.cast_one]
      have hsum : ((5 * n : ℕ) : ZMod p) + 1 = 0 := by
        have := ZMod.natCast_self p
        simp only [p, Nat.cast_add, Nat.cast_one] at this; exact this
      exact eq_neg_of_add_eq_zero_left hsum
    rw [heq]; exact (circDist_int_le_natAbs (-1)).trans (by norm_num)
  · rw [circDist_sub_eq_zero_right]
    have heq : η (.even ⟨n - 1, by omega⟩) - η .root = ((-1 : ℤ) : ZMod p) := by
      have h1 : ηN (.even ⟨n - 1, by omega⟩) = 5 * n := by dsimp only [ηN]; omega
      simp only [η, h1, ηN, Nat.cast_zero, sub_zero, Int.cast_neg, Int.cast_one]
      have hsum : ((5 * n : ℕ) : ZMod p) + 1 = 0 := by
        have := ZMod.natCast_self p
        simp only [p, Nat.cast_add, Nat.cast_one] at this; exact this
      exact eq_neg_of_add_eq_zero_left hsum
    rw [heq]; exact (circDist_int_le_natAbs (-1)).trans (by norm_num)
  · exact hdist_le _ _ (by dsimp only [ηN]; omega)
  · exact hdist_le _ _ (by dsimp only [ηN]; omega)
  · exact hdist_le _ _ (by dsimp only [ηN]; omega)
  · exact hdist_le _ _ (by dsimp only [ηN]; omega)
  · exact hdist_le _ _ (by dsimp only [ηN]; omega)

end BraceletProof

open BraceletProof

/-- **Proposition 3.9** (`prop:c5-line`): `C_{5n+1}^4` and `B_{5, n}` map homomorphically into
`(E_{(5n+1)/(2n)}^{\boxtimes 2})ᶜ`, yielding `5^D + 1 ≤ α(E_{(5n+1)/(2n)}^{\boxtimes 2D})` and
`√5 < (5^D + 1)^{1/(2D)} ≤ Θ(E_{(5n+1)/(2n)})` for every good box `B(n^D)`. -/
theorem prop_c5_line_of (hLift : stmt_lem_bracelet_lift) : stmt_prop_c5_line := by
  intro n hn
  set p := 5 * n + 1
  set q := 2 * n
  have : NeZero p := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨σ⟩ := c5_line_hom hn
  obtain ⟨η⟩ := bracelet5_to_cyclePow4 hn
  refine ⟨⟨σ⟩, ⟨σ.comp η⟩, fun D hD hgood => ?_⟩
  obtain ⟨⟨O, col, φ, _, _, hcol_adj⟩, _⟩ := hLift D 5 (fun _ => n) (by norm_num) (fun _ => hn) hgood
  let Ψ : Fin (5 ^ D + 1) → (Fin (2 * D) → ZMod p) := fun u idx =>
    σ (η (φ ⟨idx.1 / 2, by omega⟩ u)) ⟨idx.1 % 2, Nat.mod_lt _ (by norm_num)⟩
  have hΨ_sep : ∀ u v : Fin (5 ^ D + 1), u ≠ v →
      ∃ idx : Fin (2 * D), Ψ u idx ≠ Ψ v idx ∧
        ¬ (fracGraph p q).Adj (Ψ u idx) (Ψ v idx) := by
    intro u v huv
    let i := col u v
    have hbi := hcol_adj i u v huv rfl
    have hc := (σ.comp η).map_rel hbi
    have hne : σ (η (φ i u)) ≠ σ (η (φ i v)) := hc.1
    have hnadj : ¬ (strongPow (fracGraph p q) 2).Adj (σ (η (φ i u))) (σ (η (φ i v))) := hc.2
    have hex : ∃ j : Fin 2, σ (η (φ i u)) j ≠ σ (η (φ i v)) j ∧
        ¬ (fracGraph p q).Adj (σ (η (φ i u)) j) (σ (η (φ i v)) j) := by
      by_contra hall
      apply hnadj
      refine ⟨hne, fun j => ?_⟩
      by_cases heq : σ (η (φ i u)) j = σ (η (φ i v)) j
      · exact Or.inl heq
      · right; by_contra hna; exact hall ⟨j, heq, hna⟩
    obtain ⟨j, hne_j, hna_j⟩ := hex
    let idx : Fin (2 * D) := ⟨2 * i.1 + j.1, by omega⟩
    have hdiv : (⟨idx.1 / 2, by omega⟩ : Fin D) = i := Fin.ext (by dsimp only [idx]; omega)
    have hmod : (⟨idx.1 % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = j :=
      Fin.ext (by dsimp only [idx]; omega)
    have hΨu : Ψ u idx = σ (η (φ i u)) j := by simp only [Ψ, hdiv, hmod]
    have hΨv : Ψ v idx = σ (η (φ i v)) j := by simp only [Ψ, hdiv, hmod]
    exact ⟨idx, by rw [hΨu, hΨv]; exact hne_j, by rw [hΨu, hΨv]; exact hna_j⟩
  have hΨ_inj : Function.Injective Ψ := fun u v h => by
    by_contra huv
    obtain ⟨idx, hne, _⟩ := hΨ_sep u v huv
    exact hne (congrFun h idx)
  have hΨ_ind : (strongPow (fracGraph p q) (2 * D)).IsIndepSet
      ((Finset.univ.image Ψ : Finset _) : Set _) := by
    intro x hx y hy hxy hadj
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨v, _, rfl⟩
    have huv : u ≠ v := fun h => hxy (by rw [h])
    obtain ⟨idx, hne, hna⟩ := hΨ_sep u v huv
    rcases hadj.2 idx with heq | ha
    · exact hne heq
    · exact hna ha
  have hind : 5 ^ D + 1 ≤ indepNum (strongPow (fracGraph p q) (2 * D)) := by
    have hcard : (Finset.univ.image Ψ).card = 5 ^ D + 1 := by
      rw [Finset.card_image_of_injective _ hΨ_inj, Finset.card_univ, Fintype.card_fin]
    rw [← hcard]
    exact le_indepNum_of_isIndepSet hΨ_ind
  have h2D_pos : 1 ≤ 2 * D := by omega
  have h2DR_pos : (0 : ℝ) < ((2 * D : ℕ) : ℝ) := Nat.cast_pos.mpr h2D_pos
  have hstrict : Real.sqrt 5 < ((5 ^ D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / ((2 * D : ℕ) : ℝ)) := by
    have hsqrt_eq : Real.sqrt 5 = ((5 : ℝ) ^ D) ^ ((1 : ℝ) / ((2 * D : ℕ) : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
      congr 1
      have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hD_ne]
    rw [hsqrt_eq]
    have hlt : ((5 : ℝ) ^ D) < ((5 ^ D + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact Real.rpow_lt_rpow (by positivity) hlt (by positivity)
  have hcap : ((5 ^ D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / ((2 * D : ℕ) : ℝ)) ≤ shannonCap (fracGraph p q) := by
    have hc : ((5 ^ D + 1 : ℕ) : ℝ) ≤ (indepNum (strongPow (fracGraph p q) (2 * D)) : ℝ) := by
      exact_mod_cast hind
    exact le_shannonCap_of_indepNum h2D_pos (Nat.cast_nonneg _) hc
  exact ⟨hind, hstrict, hcap⟩

end GoodBox
