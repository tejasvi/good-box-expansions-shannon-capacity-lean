import GoodBox.Spec2

/-!
# Lemma 3.2: Bracelet lifting (`GoodBox.lem_bracelet_lift`)

This file proves `GoodBox.lem_bracelet_lift : GoodBox.stmt_lem_bracelet_lift` (`main.tex`
l.339–358): every binary good box `B(n_0, …, n_{d-1})` lifts to a rooted symmetric
`d`-edge-coloring of `K_{M^d + 1}` with homomorphisms `φ_i` into `B_{M, n_i}` sending only the
root `O` to `.root`, yielding `M^d + 1 ≤ α(B_{M, n_0}ᶜ ⊠ ⋯ ⊠ B_{M, n_{d-1}}ᶜ)`.

We also record self-contained finite-graph `indepNum` and `shannonCap` helpers reused across
Section 3.
-/

namespace GoodBox
namespace BraceletProof

/-! ### 1. Finite-graph `indepNum`, `shannonCap`, and `Fintype (BraceletVert M n)` -/

lemma bddAbove_indepSet_cards {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove {n : ℕ | ∃ S : Finset V, S.card = n ∧ G.IsIndepSet (S : Set V)} := by
  refine ⟨Fintype.card V, ?_⟩
  rintro n ⟨S, rfl, _⟩
  exact Finset.card_le_univ S

lemma le_indepNum_of_isIndepSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) : S.card ≤ indepNum G :=
  le_csSup (bddAbove_indepSet_cards G) ⟨S, rfl, hS⟩

lemma indepNum_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    indepNum G ≤ Fintype.card V := by
  refine csSup_le ⟨0, ∅, rfl, by simp⟩ ?_
  rintro n ⟨S, rfl, _⟩
  exact Finset.card_le_univ S

lemma bddAbove_shannonCap_set {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove {r : ℝ | ∃ d : ℕ, 1 ≤ d ∧ r = ((indepNum (strongPow G d) : ℝ)) ^ ((1 : ℝ) / (d : ℝ))} := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro r ⟨d, hd, rfl⟩
  have hcard : indepNum (strongPow G d) ≤ (Fintype.card V) ^ d := by
    simpa [Fintype.card_pi] using indepNum_le_card (strongPow G d)
  have hcardR : (indepNum (strongPow G d) : ℝ) ≤ (Fintype.card V : ℝ) ^ d := by
    exact_mod_cast hcard
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  calc ((indepNum (strongPow G d) : ℝ)) ^ ((1 : ℝ) / (d : ℝ))
      ≤ ((Fintype.card V : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hcardR (by positivity)
    _ = (Fintype.card V : ℝ) ^ ((d : ℝ) * ((1 : ℝ) / (d : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    _ = (Fintype.card V : ℝ) := by
        rw [mul_one_div_cancel hd_pos.ne', Real.rpow_one]

lemma le_shannonCap_of_indepNum {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hd : 1 ≤ d) {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ (indepNum (strongPow G d) : ℝ)) :
    c ^ ((1 : ℝ) / (d : ℝ)) ≤ shannonCap G := by
  have h1 : c ^ ((1 : ℝ) / (d : ℝ)) ≤ ((indepNum (strongPow G d) : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.rpow_le_rpow hc0 hc (by positivity)
  exact h1.trans (le_csSup (bddAbove_shannonCap_set G) ⟨d, hd, rfl⟩)

/-- Explicit equivalence `BraceletVert M n ≃ Unit ⊕ Fin n ⊕ (Fin n × Fin (M - 1))`. -/
def braceletVertEquiv (M n : ℕ) : BraceletVert M n ≃ Unit ⊕ Fin n ⊕ (Fin n × Fin (M - 1)) where
  toFun
    | .root => Sum.inl ()
    | .even t => Sum.inr (Sum.inl t)
    | .odd t l => Sum.inr (Sum.inr (t, l))
  invFun
    | Sum.inl () => .root
    | Sum.inr (Sum.inl t) => .even t
    | Sum.inr (Sum.inr (t, l)) => .odd t l
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨⟩ | t | ⟨t, l⟩ <;> rfl

/-- `Fintype` instance for `BraceletVert M n`. -/
@[instance_reducible]
def fintypeBraceletVert (M n : ℕ) : Fintype (BraceletVert M n) :=
  Fintype.ofEquiv _ (braceletVertEquiv M n).symm

/-! ### 2. Binary skeleton parity indexing -/

lemma kSim1_two_iff {x y : ℕ} (hne : x ≠ y) :
    kSim1 2 x y ↔ Int.natAbs ((x : ℤ) - (y : ℤ)) = 1 := by
  unfold kSim1
  constructor
  · rintro (rfl | h)
    · exact absurd rfl hne
    · rcases h with h1 | ⟨h2, h3⟩
      · rcases le_total x y with hle | hle
        · simp only [max_eq_right hle, min_eq_left hle] at h1; omega
        · simp only [max_eq_left hle, min_eq_right hle] at h1; omega
      · omega
  · intro habs
    right; left
    rcases le_total x y with hle | hle
    · simp only [max_eq_right hle, min_eq_left hle]; omega
    · simp only [max_eq_left hle, min_eq_right hle]; omega

lemma kBdry1_two_iff {n x : ℕ} :
    x ∈ kBdry1 2 n ↔ 1 ≤ x ∧ x ≤ 2 * n ∧ (x = 1 ∨ x = 2 * n) := by
  unfold kBdry1
  constructor
  · rintro ⟨h1, h2, h3 | h3 | ⟨h4, h5⟩⟩
    · exact ⟨h1, h2, Or.inl h3⟩
    · exact ⟨h1, h2, Or.inr h3⟩
    · omega
  · rintro ⟨h1, h2, h3 | h3⟩
    · exact ⟨h1, h2, Or.inl h3⟩
    · exact ⟨h1, h2, Or.inr (Or.inl h3)⟩

/-- Every binary good box has `1 ≤ d` and admits a skeleton indexed by parity vectors `Fin d → Bool`. -/
lemma binary_skeleton_by_parity {d : ℕ} {ns : Fin d → ℕ} (hgood : IsGoodBox ns) :
    1 ≤ d ∧ ∃ s : (Fin d → Bool) → (Fin d → ℕ),
      (∀ p, s p ∈ kBdry 2 ns) ∧
      (∀ p i, s p i % 2 = if p i then 1 else 0) ∧
      ∀ p q, p ≠ q → ∃ i : Fin d, Int.natAbs ((s p i : ℤ) - (s q i : ℤ)) = 1 := by
  classical
  rcases hgood with ⟨S, hScard, hSbdry, hSsim⟩
  have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hScard]; exact pow_pos (by norm_num) d)
  have hd_pos : 1 ≤ d := by
    obtain ⟨x₀, hx₀⟩ := hSne
    obtain ⟨i₀, _⟩ := (hSbdry x₀ hx₀).2
    exact Fin.pos i₀
  let par : (Fin d → ℕ) → (Fin d → Bool) := fun x i => decide (x i % 2 = 1)
  have hpar_inj : Set.InjOn par S := by
    intro x hx y hy hxy
    by_contra hne
    rcases hSsim x hx y hy with rfl | ⟨i, hxi, hsimi⟩
    · exact hne rfl
    · have habs := (kSim1_two_iff hxi).mp hsimi
      have hpeq : decide (x i % 2 = 1) = decide (y i % 2 = 1) := congrFun hxy i
      have hmod : x i % 2 = y i % 2 := by
        by_cases hx1 : x i % 2 = 1 <;> by_cases hy1 : y i % 2 = 1
        · omega
        · simp [hx1, hy1] at hpeq
        · simp [hx1, hy1] at hpeq
        · omega
      omega
  have himg_eq : S.image par = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hpar_inj, hScard]
    simp
  have hsurj : ∀ p : Fin d → Bool, ∃ x ∈ S, par x = p := fun p => by
    have hp : p ∈ S.image par := by rw [himg_eq]; exact Finset.mem_univ p
    exact Finset.mem_image.mp hp
  let s : (Fin d → Bool) → (Fin d → ℕ) := fun p => Classical.choose (hsurj p)
  have hs_mem : ∀ p, s p ∈ S := fun p => (Classical.choose_spec (hsurj p)).1
  have hs_par : ∀ p, par (s p) = p := fun p => (Classical.choose_spec (hsurj p)).2
  refine ⟨hd_pos, s, fun p => hSbdry (s p) (hs_mem p), fun p i => ?_, fun p q hpq => ?_⟩
  · have hpi : decide (s p i % 2 = 1) = p i := congrFun (hs_par p) i
    cases hb : p i
    · rw [hb] at hpi; simp only [decide_eq_false_iff_not] at hpi; simp; omega
    · rw [hb] at hpi; simp only [decide_eq_true_eq] at hpi; simp [hpi]
  · have hsne : s p ≠ s q := fun h => hpq (by rw [← hs_par p, ← hs_par q, h])
    rcases hSsim (s p) (hs_mem p) (s q) (hs_mem q) with h | ⟨i, hne, hsim⟩
    · exact absurd h hsne
    · exact ⟨i, (kSim1_two_iff hne).mp hsim⟩

end BraceletProof

open BraceletProof

/-- **Lemma 3.2** (`lem:bracelet-lift`): every binary good box `B(n_0, …, n_{d-1})` lifts to a
rooted symmetric `d`-edge-coloring of `K_{M^d + 1}` into `B_{M, n_i}` for every `M ≥ 2`, giving
`M^d + 1 ≤ indepNum (strongProdFam (fun i => (braceletGraph M (ns i))ᶜ))`. -/
theorem lem_bracelet_lift : stmt_lem_bracelet_lift := by
  intro d M ns hM hns hgood
  classical
  obtain ⟨hd_pos, s, hs_bdry, hs_par, hs_adj⟩ := binary_skeleton_by_parity hgood
  let ePow : Fin (M ^ d) ≃ (Fin d → Fin M) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin d → Fin M) = M ^ d)).symm
  let eOpt : Fin (M ^ d + 1) ≃ Option (Fin d → Fin M) :=
    { toFun := fun u => if h : u.1 < M ^ d then some (ePow ⟨u.1, h⟩) else none
      invFun := fun o => match o with
        | none => Fin.last (M ^ d)
        | some c => (ePow.symm c).castSucc
      left_inv := fun u => by
        by_cases h : u.1 < M ^ d
        · simp [h]
        · have heq : u.1 = M ^ d := by omega
          simp [Fin.ext_iff, heq]
      right_inv := fun o => by
        rcases o with _ | c
        · simp
        · simp [(ePow.symm c).isLt] }
  let O : Fin (M ^ d + 1) := Fin.last (M ^ d)
  have heOpt_none : ∀ u : Fin (M ^ d + 1), eOpt u = none ↔ u = O := fun u => by
    constructor
    · intro h
      have h1 := congrArg eOpt.symm h
      rw [Equiv.symm_apply_apply] at h1
      exact h1
    · rintro rfl; simp [eOpt, O]
  let π : (Fin d → Fin M) → (Fin d → Bool) := fun c i => decide ((c i).1 ≠ 0)
  let φ : ∀ i : Fin d, Fin (M ^ d + 1) → BraceletVert M (ns i) := fun i u =>
    match eOpt u with
    | none => .root
    | some c =>
      if h0 : (c i).1 = 0 then
        .even ⟨s (π c) i / 2 - 1, by
          have hbox := (hs_bdry (π c)).1 i
          have hpar : s (π c) i % 2 = 0 := by
            have := hs_par (π c) i
            have hpi : π c i = false := by simp [π, h0]
            rwa [hpi] at this
          omega⟩
      else
        .odd ⟨s (π c) i / 2, by
          have hbox := (hs_bdry (π c)).1 i
          have hpar : s (π c) i % 2 = 1 := by
            have := hs_par (π c) i
            have hpi : π c i = true := by simp [π, h0]
            rwa [hpi] at this
          omega⟩ ⟨(c i).1 - 1, by omega⟩
  have hφ_root : ∀ i u, φ i u = .root ↔ u = O := by
    intro i u
    rw [← heOpt_none u]
    dsimp only [φ]
    cases eOpt u with
    | none => simp
    | some c => by_cases h0 : (c i).1 = 0 <;> simp [h0]
  have hφ_pos : ∀ i (u : Fin (M ^ d + 1)) (c : Fin d → Fin M), eOpt u = some c →
      braceletPos (φ i u) = s (π c) i := by
    intro i u c hc
    dsimp only [φ]
    rw [hc]
    by_cases h0 : (c i).1 = 0
    · simp only [h0, ↓reduceDIte, braceletPos]
      have hbox := (hs_bdry (π c)).1 i
      have hpar : s (π c) i % 2 = 0 := by
        have := hs_par (π c) i
        have hpi : π c i = false := by simp [π, h0]
        rwa [hpi] at this
      omega
    · simp only [h0, ↓reduceDIte, braceletPos]
      have hpar : s (π c) i % 2 = 1 := by
        have := hs_par (π c) i
        have hpi : π c i = true := by simp [π, h0]
        rwa [hpi] at this
      omega
  have hex_adj : ∀ u v : Fin (M ^ d + 1), u ≠ v →
      ∃ i : Fin d, (braceletGraph M (ns i)).Adj (φ i u) (φ i v) := by
    intro u v huv
    cases hu : eOpt u with
    | none =>
      cases hv : eOpt v with
      | none => exact absurd (eOpt.injective (hu.trans hv.symm)) huv
      | some c =>
        obtain ⟨i, hi⟩ := (hs_bdry (π c)).2
        have hi' := (kBdry1_two_iff).mp hi
        have hpos := hφ_pos i v c hv
        have huO : φ i u = .root := (hφ_root i u).mpr ((heOpt_none u).mp hu)
        have hvne : φ i v ≠ .root := fun h => by
          have := (heOpt_none v).mpr ((hφ_root i v).mp h)
          rw [hv] at this; exact Option.some_ne_none _ this
        refine ⟨i, fun h => hvne (h.symm.trans huO), Or.inl ⟨huO, ?_⟩⟩
        rw [hpos]; exact hi'.2.2
    | some c₁ =>
      cases hv : eOpt v with
      | none =>
        obtain ⟨i, hi⟩ := (hs_bdry (π c₁)).2
        have hi' := (kBdry1_two_iff).mp hi
        have hpos := hφ_pos i u c₁ hu
        have hvO : φ i v = .root := (hφ_root i v).mpr ((heOpt_none v).mp hv)
        have hune : φ i u ≠ .root := fun h => by
          have := (heOpt_none u).mpr ((hφ_root i u).mp h)
          rw [hu] at this; exact Option.some_ne_none _ this
        refine ⟨i, fun h => hune (h.trans hvO), Or.inr (Or.inl ⟨hvO, ?_⟩)⟩
        rw [hpos]; exact hi'.2.2
      | some c₂ =>
        have hcne : c₁ ≠ c₂ := fun h => huv (eOpt.injective (by rw [hu, hv, h]))
        have hune : ∀ i, φ i u ≠ .root := fun i h => by
          have := (heOpt_none u).mpr ((hφ_root i u).mp h)
          rw [hu] at this; exact Option.some_ne_none _ this
        have hvne : ∀ i, φ i v ≠ .root := fun i h => by
          have := (heOpt_none v).mpr ((hφ_root i v).mp h)
          rw [hv] at this; exact Option.some_ne_none _ this
        by_cases hπ : π c₁ = π c₂
        · have hex_i : ∃ i : Fin d, c₁ i ≠ c₂ i := by
            by_contra h; exact hcne (funext fun i => by by_contra hi; exact h ⟨i, hi⟩)
          obtain ⟨i, hci⟩ := hex_i
          have hπi : decide ((c₁ i).1 ≠ 0) = decide ((c₂ i).1 ≠ 0) := congrFun hπ i
          have hc1_nz : (c₁ i).1 ≠ 0 := fun h0 => by
            have hc2_0 : (c₂ i).1 = 0 := by simpa [h0] using hπi.symm
            exact hci (Fin.ext (h0.trans hc2_0.symm))
          have hc2_nz : (c₂ i).1 ≠ 0 := fun h0 => by
            have hc1_0 : (c₁ i).1 = 0 := by simpa [h0] using hπi
            exact hc1_nz hc1_0
          have hφne : φ i u ≠ φ i v := by
            intro h
            dsimp only [φ] at h
            rw [hu, hv] at h
            simp only [hc1_nz, hc2_nz, ↓reduceDIte] at h
            have hl : (c₁ i).1 - 1 = (c₂ i).1 - 1 := by
              injection h with _ hl; exact congrArg Fin.val hl
            exact hci (Fin.ext (by omega))
          have hpos1 := hφ_pos i u c₁ hu
          have hpos2 := hφ_pos i v c₂ hv
          have hpar : s (π c₁) i % 2 = 1 := by
            have := hs_par (π c₁) i
            have hpi : π c₁ i = true := by simp [π, hc1_nz]
            rwa [hpi] at this
          refine ⟨i, hφne, Or.inr (Or.inr ⟨hune i, hvne i, Or.inr ?_⟩)⟩
          rw [hpos1, hpos2, hπ]
          exact ⟨rfl, by rw [← hπ]; exact hpar⟩
        · obtain ⟨i, habs⟩ := hs_adj (π c₁) (π c₂) hπ
          have hpos1 := hφ_pos i u c₁ hu
          have hpos2 := hφ_pos i v c₂ hv
          have hφne : φ i u ≠ φ i v := fun h => by
            have := congrArg braceletPos h
            rw [hpos1, hpos2] at this
            omega
          refine ⟨i, hφne, Or.inr (Or.inr ⟨hune i, hvne i, Or.inl ?_⟩)⟩
          rw [hpos1, hpos2]; exact habs
  let i₀ : Fin d := ⟨0, hd_pos⟩
  let edgeSet : Fin (M ^ d + 1) → Fin (M ^ d + 1) → Finset (Fin d) := fun u v =>
    Finset.univ.filter (fun i : Fin d => (braceletGraph M (ns i)).Adj (φ i u) (φ i v))
  have hedgeSet_symm : ∀ u v, edgeSet u v = edgeSet v u := fun u v => by
    ext i; simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  let col : Fin (M ^ d + 1) → Fin (M ^ d + 1) → Fin d := fun u v =>
    if h : (edgeSet u v).Nonempty then (edgeSet u v).min' h else i₀
  have hcol_symm : ∀ u v, col u v = col v u := fun u v => by
    dsimp only [col]
    rw [hedgeSet_symm u v]
  have hcol_adj : ∀ i u v, u ≠ v → col u v = i →
      (braceletGraph M (ns i)).Adj (φ i u) (φ i v) := by
    intro i u v huv hci
    obtain ⟨j, hj⟩ := hex_adj u v huv
    have hne : (edgeSet u v).Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hmem : (edgeSet u v).min' hne ∈ edgeSet u v := Finset.min'_mem _ hne
    have hcol_eq : col u v = (edgeSet u v).min' hne := by simp only [col, hne, ↓reduceDIte]
    rw [← hcol_eq, hci] at hmem
    exact (Finset.mem_filter.mp hmem).2
  refine ⟨⟨O, col, φ, hcol_symm, hφ_root, hcol_adj⟩, ?_⟩
  let _ : ∀ i : Fin d, Fintype (BraceletVert M (ns i)) := fun i => fintypeBraceletVert M (ns i)
  let Φ : Fin (M ^ d + 1) → (∀ i : Fin d, BraceletVert M (ns i)) := fun u i => φ i u
  have hΦ_inj : Function.Injective Φ := by
    intro u v h
    by_contra huv
    have hadj := hcol_adj (col u v) u v huv rfl
    exact hadj.ne (congrFun h (col u v))
  have hΦ_ind : (strongProdFam (fun i : Fin d => (braceletGraph M (ns i))ᶜ)).IsIndepSet
      ((Finset.univ.image Φ : Finset _) : Set _) := by
    intro x hx y hy hxy hadj
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨v, _, rfl⟩
    have huv : u ≠ v := fun h => hxy (by rw [h])
    let i := col u v
    have hbi := hcol_adj i u v huv rfl
    rcases hadj.2 i with heq | hcadj
    · exact hbi.ne heq
    · exact hcadj.2 hbi
  have hcard : (Finset.univ.image Φ).card = M ^ d + 1 := by
    rw [Finset.card_image_of_injective _ hΦ_inj, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  exact le_indepNum_of_isIndepSet hΦ_ind

end GoodBox
