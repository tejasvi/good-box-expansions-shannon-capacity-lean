import GoodBox.ZhuComp
import Mathlib.Data.Nat.Bitwise

/-!
# Section 2 (Proposition 2.3): explicit `1 → (t + 2)` expansion family `ψ_{m, t}`

Constructs the explicit `(m; m + t, 2m + 1, 2m + 3, …, 2m + 2t - 1, c(m, t))`-expansion for all
`m ≥ 1` and `t ≥ 2`, where `c(m, t) = ⌊(2tm - 1)/(t - 1)⌋`, proving `GoodBox.prop_psi_mt`.
-/

namespace GoodBox

namespace ZhuProof

/-! ### Binary decoding and discrete walk lemmas -/

/-- Decode `code : Fin (2 ^ (t + 1))` into `(b : Fin t → Bool, ε : Bool)` via its bits. -/
def decodeCode (t : ℕ) (code : Fin (2 ^ (t + 1))) : (Fin t → Bool) × Bool :=
  (fun j : Fin t => Nat.testBit code.1 (j.1 + 1), Nat.testBit code.1 0)

lemma decodeCode_injective (t : ℕ) : Function.Injective (decodeCode t) := by
  intro c₁ c₂ h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  cases k with
  | zero => exact congrArg Prod.snd h
  | succ j =>
    by_cases hjt : j < t
    · exact congrFun (congrArg Prod.fst h) ⟨j, hjt⟩
    · have h1 : c₁.1 < 2 ^ (j + 1) :=
        lt_of_lt_of_le c₁.2 (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : c₂.1 < 2 ^ (j + 1) :=
        lt_of_lt_of_le c₂.2 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

def bitVal (x : Bool) : ℕ := if x then 1 else 0

lemma bitVal_le_one (x : Bool) : bitVal x ≤ 1 := by cases x <;> decide

/-- Partial sum `B_r(b) = ∑_{i < r} b_i` for `b : Fin t → Bool`. -/
def bPart {t : ℕ} (b : Fin t → Bool) (r : ℕ) : ℕ :=
  ∑ i ∈ (Finset.univ : Finset (Fin t)).filter (fun i => i.1 < r), bitVal (b i)

lemma bPart_zero {t : ℕ} (b : Fin t → Bool) : bPart b 0 = 0 := by
  unfold bPart
  have h : (Finset.univ : Finset (Fin t)).filter (fun i => i.1 < 0) = ∅ := by
    ext i; simp
  rw [h, Finset.sum_empty]

lemma bPart_succ {t : ℕ} (b : Fin t → Bool) {r : ℕ} (hr : r < t) :
    bPart b (r + 1) = bPart b r + bitVal (b ⟨r, hr⟩) := by
  unfold bPart
  have hsplit : (Finset.univ : Finset (Fin t)).filter (fun i => i.1 < r + 1) =
      insert ⟨r, hr⟩ ((Finset.univ : Finset (Fin t)).filter (fun i => i.1 < r)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨r, hr⟩ : Fin t) ∉ (Finset.univ : Finset (Fin t)).filter (fun i => i.1 < r) := by
    simp
  rw [hsplit, Finset.sum_insert hnot, add_comm]

lemma bPart_le {t : ℕ} (b : Fin t → Bool) (r : ℕ) : bPart b r ≤ r := by
  induction r with
  | zero => rw [bPart_zero]
  | succ r ih =>
    by_cases hr : r < t
    · rw [bPart_succ b hr]
      have := bitVal_le_one (b ⟨r, hr⟩)
      omega
    · have heq : bPart b (r + 1) = bPart b r := by
        unfold bPart
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      omega

lemma exists_first_true {t : ℕ} (b : Fin t → Bool) (hpos : 1 ≤ bPart b t) :
    ∃ j : Fin t, b j = true ∧ bPart b j.1 = 0 := by
  have hne : ((Finset.univ : Finset (Fin t)).filter (fun i => b i = true)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hz : bPart b t = 0 := by
      unfold bPart
      refine Finset.sum_eq_zero fun i _ => ?_
      have hbi : b i = false := by
        cases h' : b i
        · rfl
        · have : i ∈ (Finset.univ : Finset (Fin t)).filter (fun i => b i = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, h'⟩
          rw [h] at this; exact (Finset.notMem_empty i this).elim
      simp [bitVal, hbi]
    omega
  let j := ((Finset.univ : Finset (Fin t)).filter (fun i => b i = true)).min' hne
  have hjmem : j ∈ (Finset.univ : Finset (Fin t)).filter (fun i => b i = true) :=
    Finset.min'_mem _ hne
  refine ⟨j, (Finset.mem_filter.mp hjmem).2, ?_⟩
  unfold bPart
  refine Finset.sum_eq_zero fun i hi => ?_
  have hij : i.1 < j.1 := (Finset.mem_filter.mp hi).2
  have hbi : b i = false := by
    cases h' : b i
    · rfl
    · have him : i ∈ (Finset.univ : Finset (Fin t)).filter (fun i => b i = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, h'⟩
      have hle : j ≤ i := Finset.min'_le _ i him
      exact absurd hle (not_le_of_gt hij)
  simp [bitVal, hbi]

lemma exists_first_false {t : ℕ} (b : Fin t → Bool) (hlt : bPart b t < t) :
    ∃ j : Fin t, b j = false ∧ bPart b j.1 = j.1 := by
  have hne : ((Finset.univ : Finset (Fin t)).filter (fun i => b i = false)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hall : bPart b t = t := by
      unfold bPart
      have hf : (Finset.univ : Finset (Fin t)).filter (fun i => i.1 < t) = Finset.univ := by
        ext i; simp
      rw [hf]
      have h1 : ∀ i : Fin t, bitVal (b i) = 1 := fun i => by
        cases h' : b i
        · have : i ∈ (Finset.univ : Finset (Fin t)).filter (fun i => b i = false) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, h'⟩
          rw [h] at this; exact (Finset.notMem_empty i this).elim
        · rfl
      simp [h1]
    omega
  let j := ((Finset.univ : Finset (Fin t)).filter (fun i => b i = false)).min' hne
  have hjmem : j ∈ (Finset.univ : Finset (Fin t)).filter (fun i => b i = false) :=
    Finset.min'_mem _ hne
  refine ⟨j, (Finset.mem_filter.mp hjmem).2, ?_⟩
  unfold bPart
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin t)).filter (fun i => i.1 < j.1), bitVal (b i) = 1 := by
    intro i hi
    have hij : i.1 < j.1 := (Finset.mem_filter.mp hi).2
    cases h' : b i
    · have him : i ∈ (Finset.univ : Finset (Fin t)).filter (fun i => b i = false) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, h'⟩
      exact absurd (Finset.min'_le _ i him) (not_le_of_gt hij)
    · rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hcard : ((Finset.univ : Finset (Fin t)).filter (fun i => i.1 < j.1)).card = j.1 := by
    have hinj : Function.Injective (fun r : Fin j.1 => (⟨r.1, lt_trans r.2 j.2⟩ : Fin t)) :=
      fun _ _ h => Fin.ext (congrArg (fun x : Fin t => x.1) h)
    have himg : Finset.univ.image (fun r : Fin j.1 => (⟨r.1, lt_trans r.2 j.2⟩ : Fin t)) =
        (Finset.univ : Finset (Fin t)).filter (fun i => i.1 < j.1) := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨r, hr⟩ => by rw [← hr]; exact r.2, fun hi => ⟨⟨i.1, hi⟩, rfl⟩⟩
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  exact hcard

/-- First exit from `{0, -1}` of a discrete walk with step size `≤ 1` starting at `0`. -/
lemma walk_exit_zero_neg_one {t : ℕ} (Δ : ℕ → ℤ) (h0 : Δ 0 = 0)
    (hstep : ∀ r < t, -1 ≤ Δ (r + 1) - Δ r ∧ Δ (r + 1) - Δ r ≤ 1)
    (hout : Δ t ≠ 0 ∧ Δ t ≠ -1) :
    ∃ j < t, (Δ j = 0 ∧ Δ (j + 1) - Δ j = 1) ∨ (Δ j = -1 ∧ Δ (j + 1) - Δ j = -1) := by
  have hex : ∃ r ≤ t, Δ r ≠ 0 ∧ Δ r ≠ -1 := ⟨t, le_rfl, hout⟩
  classical
  let k := Nat.find hex
  have hk_spec : k ≤ t ∧ Δ k ≠ 0 ∧ Δ k ≠ -1 := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    rw [hk', h0] at hk_spec
    exact hk_spec.2.1 rfl
  let j := k - 1
  have hjt : j < t := by omega
  have hj_eq : j + 1 = k := by omega
  have hj_in : Δ j = 0 ∨ Δ j = -1 := by
    by_contra hnot
    have hlt : j < k := by omega
    have := Nat.find_min hex hlt
    exact this ⟨by omega, fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
  have hst := hstep j hjt
  refine ⟨j, hjt, ?_⟩
  rw [hj_eq] at hst ⊢
  rcases hj_in with h | h <;> omega

/-- First exit from `{0}` of a discrete walk with step size `≤ 1` starting at `0`. -/
lemma walk_exit_zero {t : ℕ} (Δ : ℕ → ℤ) (h0 : Δ 0 = 0)
    (hstep : ∀ r < t, -1 ≤ Δ (r + 1) - Δ r ∧ Δ (r + 1) - Δ r ≤ 1)
    (hout : Δ t ≠ 0) :
    ∃ j < t, Δ j = 0 ∧ (Δ (j + 1) - Δ j = 1 ∨ Δ (j + 1) - Δ j = -1) := by
  have hex : ∃ r ≤ t, Δ r ≠ 0 := ⟨t, le_rfl, hout⟩
  classical
  let k := Nat.find hex
  have hk_spec : k ≤ t ∧ Δ k ≠ 0 := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    rw [hk', h0] at hk_spec
    exact hk_spec.2 rfl
  let j := k - 1
  have hjt : j < t := by omega
  have hj_eq : j + 1 = k := by omega
  have hj0 : Δ j = 0 := by
    by_contra hne
    exact Nat.find_min hex (by omega : j < k) ⟨by omega, hne⟩
  have hst := hstep j hjt
  refine ⟨j, hjt, hj0, ?_⟩
  rw [hj_eq] at hst ⊢
  omega

/-- First hit of `≤ -2` of a discrete walk with step size `≤ 1` starting at `0`. -/
lemma walk_hit_neg_two {t : ℕ} (Δ : ℕ → ℤ) (h0 : Δ 0 = 0)
    (hstep : ∀ r < t, -1 ≤ Δ (r + 1) - Δ r ∧ Δ (r + 1) - Δ r ≤ 1)
    (hout : Δ t ≤ -2) :
    ∃ j < t, Δ j = -1 ∧ Δ (j + 1) - Δ j = -1 := by
  have hex : ∃ r ≤ t, Δ r ≤ -2 := ⟨t, le_rfl, hout⟩
  classical
  let k := Nat.find hex
  have hk_spec : k ≤ t ∧ Δ k ≤ -2 := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    rw [hk', h0] at hk_spec
    omega
  let j := k - 1
  have hjt : j < t := by omega
  have hj_eq : j + 1 = k := by omega
  have hj_gt : -1 ≤ Δ j := by
    by_contra hnot
    exact Nat.find_min hex (by omega : j < k) ⟨by omega, by omega⟩
  have hst := hstep j hjt
  refine ⟨j, hjt, ?_⟩
  rw [hj_eq] at hst ⊢
  omega

/-- Clamping Lipschitz lemma: if `0 ≤ N' - N ≤ d` with `1 ≤ d`, then
`w' - w ∈ {0, 1}` where `w = min c (max 1 (N / d))`. -/
lemma clamp_div_diff {c d N N' : ℕ} (hd : 1 ≤ d) (hlo : N ≤ N') (hhi : N' ≤ N + d) :
    let w := min c (max 1 (N / d))
    let w' := min c (max 1 (N' / d))
    w ≤ w' ∧ w' ≤ w + 1 := by
  have h1 : N / d ≤ N' / d := Nat.div_le_div_right hlo
  have h2 : N' / d ≤ N / d + 1 := by
    calc N' / d ≤ (N + d) / d := Nat.div_le_div_right hhi
      _ = N / d + 1 := Nat.add_div_right N hd
  omega

/-! ### Construction and verification of `ψ_{m, t}` (Proposition 2.3) -/

def psiN (t s B : ℕ) : ℕ := t * s + t - 2 - B

def psiW (m t s B : ℕ) : ℕ := min (cTop m t) (max 1 (psiN t s B / (t - 1)))

lemma cTop_ge_two {m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) : 2 ≤ cTop m t := by
  unfold cTop
  rw [Nat.le_div_iff_mul_le (by omega)]
  have h1 : 2 * (t - 1) + 2 = 2 * t := by omega
  have h2 : 2 * t ≤ 2 * t * m := Nat.le_mul_of_pos_right (2 * t) hm
  omega

lemma psiW_bounds {m t s B : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) :
    1 ≤ psiW m t s B ∧ psiW m t s B ≤ cTop m t := by
  have hc := cTop_ge_two hm ht
  unfold psiW
  omega

/-- Explicit map `ψ_{m, t}` indexed by `(s, b, ε)`. -/
def psiMap (m t : ℕ) (s : ℕ) (b : Fin t → Bool) (ε : Bool) : Fin (t + 2) → ℕ :=
  fun idx =>
    if h0 : idx.1 = 0 then s + 2 * bPart b t
    else if h : idx.1 ≤ t then
      2 * (s + 2 * bPart b (idx.1 - 1)) - bitVal (b ⟨idx.1 - 1, by omega⟩) + 2 * bitVal ε
    else
      2 * psiW m t s (bPart b t) - bitVal ε

lemma psiMap_box {m t s : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) (hs1 : 1 ≤ s) (hs2 : s ≤ 2 * m)
    (b : Fin t → Bool) (ε : Bool) :
    psiMap m t s b ε ∈ kBox 2 (fun idx : Fin (t + 2) =>
      if idx.1 = 0 then m + t
      else if idx.1 ≤ t then 2 * m + 2 * (idx.1 - 1) + 1
      else cTop m t) := by
  intro idx
  have hB : bPart b t ≤ t := bPart_le b t
  have hw := psiW_bounds (s := s) (B := bPart b t) hm ht
  have hε := bitVal_le_one ε
  dsimp only [psiMap]
  by_cases h0 : idx.1 = 0
  · simp only [h0, ↓reduceDIte, ↓reduceIte]; omega
  · by_cases hle : idx.1 ≤ t
    · simp only [h0, hle, ↓reduceDIte, ↓reduceIte]
      have hBj : bPart b (idx.1 - 1) ≤ idx.1 - 1 := bPart_le b (idx.1 - 1)
      have hbj := bitVal_le_one (b ⟨idx.1 - 1, by omega⟩)
      omega
    · simp only [h0, hle, ↓reduceDIte, ↓reduceIte]; omega

lemma psiMap_injective {m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t)
    {s₁ s₂ : ℕ} (_hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    {b₁ b₂ : Fin t → Bool} {ε₁ ε₂ : Bool}
    (heq : psiMap m t s₁ b₁ ε₁ = psiMap m t s₂ b₂ ε₂) :
    s₁ = s₂ ∧ b₁ = b₂ ∧ ε₁ = ε₂ := by
  have hw1 := (psiW_bounds (s := s₁) (B := bPart b₁ t) hm ht).1
  have hw2 := (psiW_bounds (s := s₂) (B := bPart b₂ t) hm ht).1
  have hlast := congrFun heq ⟨t + 1, by omega⟩
  dsimp only [psiMap] at hlast
  have hnot0 : t + 1 ≠ 0 := by omega
  have hnotle : ¬ t + 1 ≤ t := by omega
  simp only [hnot0, hnotle, ↓reduceDIte] at hlast
  have hε : ε₁ = ε₂ := by
    cases ε₁ <;> cases ε₂ <;> simp [bitVal] at hlast ⊢ <;> omega
  subst hε
  have hb : b₁ = b₂ := by
    funext j
    have hj := congrFun heq ⟨j.1 + 1, by omega⟩
    dsimp only [psiMap] at hj
    have h1 : j.1 + 1 ≠ 0 := by omega
    have h2 : j.1 + 1 ≤ t := by omega
    simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel] at hj
    cases hb1 : b₁ j <;> cases hb2 : b₂ j
    · rfl
    · simp [bitVal, hb1, hb2] at hj; omega
    · simp [bitVal, hb1, hb2] at hj; omega
    · rfl
  subst hb
  have h0 := congrFun heq ⟨0, by omega⟩
  dsimp only [psiMap] at h0
  simp only [↓reduceDIte] at h0
  exact ⟨by omega, rfl, rfl⟩

lemma psiMap_bdry {m t s : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t)
    (hbdry : s ∈ kBdry1 2 m) (b : Fin t → Bool) (ε : Bool) :
    psiMap m t s b ε ∈ kBdry 2 (fun idx : Fin (t + 2) =>
      if idx.1 = 0 then m + t
      else if idx.1 ≤ t then 2 * m + 2 * (idx.1 - 1) + 1
      else cTop m t) := by
  obtain ⟨hs1, hs2, hs_end⟩ := kBdry1_two_iff.mp hbdry
  have hbox := psiMap_box hm ht hs1 hs2 b ε
  refine ⟨hbox, ?_⟩
  have hBt : bPart b t ≤ t := bPart_le b t
  rcases hs_end with rfl | rfl
  · -- `s = 1`
    by_cases hB0 : bPart b t = 0
    · refine ⟨⟨0, by omega⟩, kBdry1_two_iff.mpr ?_⟩
      refine ⟨(hbox ⟨0, by omega⟩).1, (hbox ⟨0, by omega⟩).2, Or.inl ?_⟩
      dsimp only [psiMap]; simp [hB0]
    · cases ε with
      | false =>
        obtain ⟨j, hbj, hBj⟩ := exists_first_true b (by omega)
        refine ⟨⟨j.1 + 1, by omega⟩, kBdry1_two_iff.mpr ?_⟩
        refine ⟨(hbox ⟨j.1 + 1, by omega⟩).1, (hbox ⟨j.1 + 1, by omega⟩).2, Or.inl ?_⟩
        dsimp only [psiMap]
        have h1 : j.1 + 1 ≠ 0 := by omega
        have h2 : j.1 + 1 ≤ t := by omega
        simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel, hBj, hbj]
        have ht1 : bitVal true = 1 := rfl
        have hf0 : bitVal false = 0 := rfl
        rw [ht1, hf0]
      | true =>
        refine ⟨⟨t + 1, by omega⟩, kBdry1_two_iff.mpr ?_⟩
        refine ⟨(hbox ⟨t + 1, by omega⟩).1, (hbox ⟨t + 1, by omega⟩).2, Or.inl ?_⟩
        dsimp only [psiMap]
        have hnot0 : t + 1 ≠ 0 := by omega
        have hnotle : ¬ t + 1 ≤ t := by omega
        simp only [hnot0, hnotle, ↓reduceDIte]
        have hN : psiN t 1 (bPart b t) < 2 * (t - 1) := by unfold psiN; omega
        have hdiv : psiN t 1 (bPart b t) / (t - 1) ≤ 1 := by
          have := (Nat.div_lt_iff_lt_mul (by omega : 0 < t - 1)).mpr (by omega : psiN t 1 (bPart b t) < 2 * (t - 1))
          omega
        have hc := cTop_ge_two hm ht
        have hw1 : psiW m t 1 (bPart b t) = 1 := by unfold psiW; omega
        simp [hw1, bitVal]
  · -- `s = 2 * m`
    by_cases hBt_eq : bPart b t = t
    · refine ⟨⟨0, by omega⟩, kBdry1_two_iff.mpr ?_⟩
      refine ⟨(hbox ⟨0, by omega⟩).1, (hbox ⟨0, by omega⟩).2, Or.inr ?_⟩
      dsimp only [psiMap]; simp [hBt_eq]; omega
    · cases ε with
      | true =>
        obtain ⟨j, hbj, hBj⟩ := exists_first_false b (by omega)
        refine ⟨⟨j.1 + 1, by omega⟩, kBdry1_two_iff.mpr ?_⟩
        refine ⟨(hbox ⟨j.1 + 1, by omega⟩).1, (hbox ⟨j.1 + 1, by omega⟩).2, Or.inr ?_⟩
        dsimp only [psiMap]
        have h1 : j.1 + 1 ≠ 0 := by omega
        have h2 : j.1 + 1 ≤ t := by omega
        simp only [h1, h2, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel, hBj, hbj]
        have ht1 : bitVal true = 1 := rfl
        have hf0 : bitVal false = 0 := rfl
        rw [ht1, hf0]; omega
      | false =>
        refine ⟨⟨t + 1, by omega⟩, kBdry1_two_iff.mpr ?_⟩
        refine ⟨(hbox ⟨t + 1, by omega⟩).1, (hbox ⟨t + 1, by omega⟩).2, Or.inr ?_⟩
        dsimp only [psiMap]
        have hnot0 : t + 1 ≠ 0 := by omega
        have hnotle : ¬ t + 1 ≤ t := by omega
        simp only [hnot0, hnotle, ↓reduceDIte, ↓reduceIte]
        have hN : 2 * t * m - 1 ≤ psiN t (2 * m) (bPart b t) := by
          unfold psiN
          have hmul : t * (2 * m) = 2 * t * m := by ring
          omega
        have hdiv : cTop m t ≤ psiN t (2 * m) (bPart b t) / (t - 1) :=
          Nat.div_le_div_right hN
        have hwc : psiW m t (2 * m) (bPart b t) = cTop m t := by unfold psiW; omega
        simp [hwc, bitVal]

lemma psiMap_sim_same_eps {m t s s' : ℕ} (ht : 2 ≤ t) (hs : 1 ≤ s)
    (hle : s ≤ s') (hdiff : s' ≤ s + 1) (b b' : Fin t → Bool) (ε : Bool) :
    kSim 2 (psiMap m t s b ε) (psiMap m t s' b' ε) := by
  let Δ : ℕ → ℤ := fun r => (bPart b' r : ℤ) - (bPart b r : ℤ)
  have hΔ0 : Δ 0 = 0 := by simp [Δ, bPart_zero]
  have hΔstep : ∀ r (hr : r < t), Δ (r + 1) - Δ r =
      (bitVal (b' ⟨r, hr⟩) : ℤ) - (bitVal (b ⟨r, hr⟩) : ℤ) := fun r hr => by
    dsimp only [Δ]; rw [bPart_succ b hr, bPart_succ b' hr]; push_cast; ring
  have hΔlip : ∀ r < t, -1 ≤ Δ (r + 1) - Δ r ∧ Δ (r + 1) - Δ r ≤ 1 := fun r hr => by
    rw [hΔstep r hr]
    have := bitVal_le_one (b ⟨r, hr⟩); have := bitVal_le_one (b' ⟨r, hr⟩)
    omega
  have hz_diff : ∀ j (hj : j < t),
      (psiMap m t s' b' ε ⟨j + 1, by omega⟩ : ℤ) - (psiMap m t s b ε ⟨j + 1, by omega⟩ : ℤ) =
        2 * ((s' : ℤ) - (s : ℤ)) + 4 * Δ j - (Δ (j + 1) - Δ j) := fun j hj => by
    dsimp only [psiMap]
    have h1 : j + 1 ≠ 0 := by omega
    have h2 : j + 1 ≤ t := by omega
    simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel]
    have hb1 := bitVal_le_one (b ⟨j, hj⟩); have hb2 := bitVal_le_one (b' ⟨j, hj⟩)
    rw [hΔstep j hj]
    dsimp only [Δ]
    omega
  by_cases hss : s' = s
  · subst hss
    by_cases hbb : b = b'
    · subst hbb; exact kSim_two_iff.mpr (Or.inl rfl)
    · have hex : ∃ j : Fin t, b j ≠ b' j := by
        by_contra hall; apply hbb; funext j; by_contra hne; exact hall ⟨j, hne⟩
      have hne_f : ((Finset.univ : Finset (Fin t)).filter (fun j => b j ≠ b' j)).Nonempty :=
        let ⟨j, hj⟩ := hex; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let j := ((Finset.univ : Finset (Fin t)).filter (fun j => b j ≠ b' j)).min' hne_f
      have hjne : b j ≠ b' j := (Finset.mem_filter.mp (Finset.min'_mem _ hne_f)).2
      have hΔj : Δ j.1 = 0 := by
        dsimp only [Δ, bPart]
        have heq : ∑ i ∈ (Finset.univ : Finset (Fin t)).filter (fun i => i.1 < j.1), bitVal (b' i) =
            ∑ i ∈ (Finset.univ : Finset (Fin t)).filter (fun i => i.1 < j.1), bitVal (b i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hij : i < j := (Finset.mem_filter.mp hi).2
          have hbi : b i = b' i := by
            by_contra hne
            exact absurd (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
              (not_le_of_gt hij)
          rw [hbi]
        omega
      have hst : Δ (j.1 + 1) - Δ j.1 = 1 ∨ Δ (j.1 + 1) - Δ j.1 = -1 := by
        rw [hΔstep j.1 j.2]
        cases h1 : b j <;> cases h2 : b' j <;> simp [bitVal, h1, h2] at hjne ⊢
      refine kSim_two_of_int_diff ⟨j.1 + 1, by omega⟩ ?_
      rw [hz_diff j.1 j.2]
      omega
  · have hs_eq : s' = s + 1 := by omega
    by_cases hΔt : Δ t = 0 ∨ Δ t = -1
    · refine kSim_two_of_int_diff ⟨0, by omega⟩ ?_
      dsimp only [psiMap]; simp only [↓reduceDIte]; dsimp only [Δ] at hΔt; omega
    · obtain ⟨j, hjt, hjcase⟩ := walk_exit_zero_neg_one Δ hΔ0 hΔlip
        ⟨fun h => hΔt (Or.inl h), fun h => hΔt (Or.inr h)⟩
      refine kSim_two_of_int_diff ⟨j + 1, by omega⟩ ?_
      rw [hz_diff j hjt]
      rcases hjcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

lemma psiMap_sim_diff_eps {m t s s' : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t)
    (hs : 1 ≤ s) (hs' : 1 ≤ s') (hsim : kSim1 2 s s') (b b' : Fin t → Bool) :
    kSim 2 (psiMap m t s b false) (psiMap m t s' b' true) := by
  let Δ : ℕ → ℤ := fun r => (bPart b' r : ℤ) - (bPart b r : ℤ)
  have hΔ0 : Δ 0 = 0 := by simp [Δ, bPart_zero]
  have hΔstep : ∀ r (hr : r < t), Δ (r + 1) - Δ r =
      (bitVal (b' ⟨r, hr⟩) : ℤ) - (bitVal (b ⟨r, hr⟩) : ℤ) := fun r hr => by
    dsimp only [Δ]; rw [bPart_succ b hr, bPart_succ b' hr]; push_cast; ring
  have hΔlip : ∀ r < t, -1 ≤ Δ (r + 1) - Δ r ∧ Δ (r + 1) - Δ r ≤ 1 := fun r hr => by
    rw [hΔstep r hr]
    have := bitVal_le_one (b ⟨r, hr⟩); have := bitVal_le_one (b' ⟨r, hr⟩)
    omega
  have hz_diff : ∀ j (hj : j < t),
      (psiMap m t s' b' true ⟨j + 1, by omega⟩ : ℤ) -
        (psiMap m t s b false ⟨j + 1, by omega⟩ : ℤ) =
        2 * ((s' : ℤ) - (s : ℤ)) + 2 + 4 * Δ j - (Δ (j + 1) - Δ j) := fun j hj => by
    dsimp only [psiMap]
    have h1 : j + 1 ≠ 0 := by omega
    have h2 : j + 1 ≤ t := by omega
    simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel]
    have hb1 := bitVal_le_one (b ⟨j, hj⟩); have hb2 := bitVal_le_one (b' ⟨j, hj⟩)
    have ht1 : bitVal true = 1 := rfl
    have hf0 : bitVal false = 0 := rfl
    rw [ht1, hf0, hΔstep j hj]; dsimp only [Δ]; omega
  have hw_sep : psiN t s (bPart b t) ≤ psiN t s' (bPart b' t) →
      psiN t s' (bPart b' t) ≤ psiN t s (bPart b t) + (t - 1) →
      kSim 2 (psiMap m t s b false) (psiMap m t s' b' true) := fun hlo hhi => by
    have hw := clamp_div_diff (c := cTop m t) (by omega : 1 ≤ t - 1) hlo hhi
    have hw1 := (psiW_bounds (s := s) (B := bPart b t) hm ht).1
    have hw2 := (psiW_bounds (s := s') (B := bPart b' t) hm ht).1
    refine kSim_two_of_int_diff ⟨t + 1, by omega⟩ ?_
    dsimp only [psiMap]
    have hnot0 : t + 1 ≠ 0 := by omega
    have hnotle : ¬ t + 1 ≤ t := by omega
    simp only [hnot0, hnotle, ↓reduceDIte]
    have ht1 : bitVal true = 1 := rfl
    have hf0 : bitVal false = 0 := rfl
    rw [ht1, hf0]
    have hw' : psiW m t s (bPart b t) ≤ psiW m t s' (bPart b' t) ∧
        psiW m t s' (bPart b' t) ≤ psiW m t s (bPart b t) + 1 := hw
    omega
  have hB : bPart b t ≤ t := bPart_le b t
  have hB' : bPart b' t ≤ t := bPart_le b' t
  have hss : s' = s ∨ s' + 1 = s ∨ s' = s + 1 := by
    rw [kSim1_two_iff_int, abs_le] at hsim; omega
  rcases hss with heq | hsub | hadd
  · -- Subcase B1 (`s' = s`)
    subst heq
    by_cases hΔt : Δ t = 0 ∨ Δ t = -1
    · refine hw_sep ?_ ?_
      · unfold psiN; dsimp only [Δ] at hΔt; have : t ≤ t * s' := Nat.le_mul_of_pos_right t hs'; omega
      · unfold psiN; dsimp only [Δ] at hΔt; have : t ≤ t * s' := Nat.le_mul_of_pos_right t hs'; omega
    · obtain ⟨j, hjt, hjcase⟩ := walk_exit_zero_neg_one Δ hΔ0 hΔlip
        ⟨fun h => hΔt (Or.inl h), fun h => hΔt (Or.inr h)⟩
      refine kSim_two_of_int_diff ⟨j + 1, by omega⟩ ?_
      rw [hz_diff j hjt]
      rcases hjcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · -- Subcase B2 (`s' + 1 = s`)
    by_cases hΔt : Δ t = 0
    · refine kSim_two_of_int_diff ⟨0, by omega⟩ ?_
      dsimp only [psiMap]; simp only [↓reduceDIte]; dsimp only [Δ] at hΔt; omega
    · obtain ⟨j, hjt, hj0, hst⟩ := walk_exit_zero Δ hΔ0 hΔlip hΔt
      refine kSim_two_of_int_diff ⟨j + 1, by omega⟩ ?_
      rw [hz_diff j hjt]
      omega
  · -- Subcase B3 (`s' = s + 1`)
    by_cases hΔt : Δ t = 0 ∨ Δ t = -1
    · refine kSim_two_of_int_diff ⟨0, by omega⟩ ?_
      dsimp only [psiMap]; simp only [↓reduceDIte]; dsimp only [Δ] at hΔt; omega
    · by_cases hneg : Δ t ≤ -2
      · obtain ⟨j, hjt, hj1, hj2⟩ := walk_hit_neg_two Δ hΔ0 hΔlip hneg
        refine kSim_two_of_int_diff ⟨j + 1, by omega⟩ ?_
        rw [hz_diff j hjt]
        omega
      · have hposΔ : 1 ≤ Δ t := by omega
        have hts : t * s' = t * s + t := by rw [hadd, mul_add, mul_one]
        have hts_ge : t ≤ t * s := Nat.le_mul_of_pos_right t hs
        refine hw_sep ?_ ?_
        · unfold psiN; dsimp only [Δ] at hposΔ; omega
        · unfold psiN; dsimp only [Δ] at hposΔ; omega

end ZhuProof

/-- **Proposition 2.3** (`prop:psi-mt`): explicit `1 → (t + 2)` expansion for all `m ≥ 1, t ≥ 2`. -/
theorem prop_psi_mt : stmt_prop_psi_mt := by
  intro m t hm ht
  let ψ : {s : ℕ // 1 ≤ s ∧ s ≤ 2 * m} × Fin (2 ^ (t + 2 - 1)) → (Fin (t + 2) → ℕ) :=
    fun p =>
      let be := ZhuProof.decodeCode t p.2
      ZhuProof.psiMap m t p.1.1 be.1 be.2
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨s₁, hs₁⟩, c₁⟩ ⟨⟨s₂, hs₂⟩, c₂⟩ heq
    obtain ⟨hs, hb, hε⟩ := ZhuProof.psiMap_injective hm ht hs₁.1 hs₂.1 heq
    have hcode : c₁ = c₂ := ZhuProof.decodeCode_injective t (Prod.ext hb hε)
    exact Prod.ext (Subtype.ext hs) hcode
  · rintro ⟨⟨s, hs1, hs2⟩, c⟩
    exact ZhuProof.psiMap_box hm ht hs1 hs2 _ _
  · rintro ⟨s, hs1, hs2⟩ c hbdry
    exact ZhuProof.psiMap_bdry hm ht hbdry _ _
  · rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ c₁ c₂ hsim
    dsimp only at hsim
    dsimp only [ψ]
    rcases h1 : ZhuProof.decodeCode t c₁ with ⟨b₁, ε₁⟩
    rcases h2 : ZhuProof.decodeCode t c₂ with ⟨b₂, ε₂⟩
    cases ε₁ <;> cases ε₂
    · by_cases hle : s₁ ≤ s₂
      · exact ZhuProof.psiMap_sim_same_eps ht hs₁.1 hle
          (by rw [ZhuProof.kSim1_two_iff_int, abs_le] at hsim; omega) b₁ b₂ false
      · exact ZhuProof.kSim_two_symm (ZhuProof.psiMap_sim_same_eps ht hs₂.1 (by omega)
          (by rw [ZhuProof.kSim1_two_iff_int, abs_le] at hsim; omega) b₂ b₁ false)
    · exact ZhuProof.psiMap_sim_diff_eps hm ht hs₁.1 hs₂.1 hsim b₁ b₂
    · exact ZhuProof.kSim_two_symm
        (ZhuProof.psiMap_sim_diff_eps hm ht hs₂.1 hs₁.1 (ZhuProof.kSim1_two_symm hsim) b₂ b₁)
    · by_cases hle : s₁ ≤ s₂
      · exact ZhuProof.psiMap_sim_same_eps ht hs₁.1 hle
          (by rw [ZhuProof.kSim1_two_iff_int, abs_le] at hsim; omega) b₁ b₂ true
      · exact ZhuProof.kSim_two_symm (ZhuProof.psiMap_sim_same_eps ht hs₂.1 (by omega)
          (by rw [ZhuProof.kSim1_two_iff_int, abs_le] at hsim; omega) b₂ b₁ true)

end GoodBox
