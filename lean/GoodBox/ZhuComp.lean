import GoodBox.Spec
import Mathlib.Tactic.Ring

/-!
# Section 2 (Lemma 2.2): binary good-box composition and Zhu's 2-ary expansion

Characterizes the `k = 2` boundary and separation relations (`kBdry1 2`, `kSim1 2`, `kSim 2`),
proves Lemma 2.2 (`GoodBox.lem_comp`), permutation invariance of `IsGoodBox`, the base box `B(1)`,
and Zhu's `1 → 2` expansion `(m; m + 1, 2m)`.
-/

namespace GoodBox

namespace ZhuProof

/-! ### Binary (`k = 2`) boundary and separation characterizations -/

lemma kBdry1_two_iff {n x : ℕ} :
    x ∈ kBdry1 2 n ↔ 1 ≤ x ∧ x ≤ 2 * n ∧ (x = 1 ∨ x = 2 * n) := by
  unfold kBdry1
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3 | h4 | ⟨h5, h6⟩⟩
    · exact ⟨h1, h2, Or.inl h3⟩
    · exact ⟨h1, h2, Or.inr h4⟩
    · omega
  · rintro ⟨h1, h2, h3 | h4⟩
    · exact ⟨h1, h2, Or.inl h3⟩
    · exact ⟨h1, h2, Or.inr (Or.inl h4)⟩

lemma kSim1_two_iff {x y : ℕ} :
    kSim1 2 x y ↔ x = y ∨ max x y - min x y = 1 := by
  unfold kSim1
  constructor
  · rintro (rfl | h1 | ⟨h2, h3⟩)
    · exact Or.inl rfl
    · exact Or.inr h1
    · omega
  · rintro (rfl | h1)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h1)

lemma kSim1_two_iff_int {x y : ℕ} :
    kSim1 2 x y ↔ |(x : ℤ) - (y : ℤ)| ≤ 1 := by
  rw [kSim1_two_iff]
  constructor
  · rintro (rfl | h)
    · simp
    · rw [abs_le]; omega
  · intro h
    rw [abs_le] at h
    omega

lemma kSim1_two_symm {x y : ℕ} (h : kSim1 2 x y) : kSim1 2 y x := by
  rw [kSim1_two_iff_int] at h ⊢
  rwa [abs_sub_comm]

lemma kSim_two_iff {d : ℕ} {x y : Fin d → ℕ} :
    kSim 2 x y ↔ x = y ∨ ∃ i : Fin d, max (x i) (y i) - min (x i) (y i) = 1 := by
  unfold kSim
  constructor
  · rintro (rfl | ⟨i, hne, hsim⟩)
    · exact Or.inl rfl
    · rcases kSim1_two_iff.mp hsim with heq | h1
      · exact (hne heq).elim
      · exact Or.inr ⟨i, h1⟩
  · rintro (rfl | ⟨i, h1⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨i, by omega, kSim1_two_iff.mpr (Or.inr h1)⟩

lemma kSim_two_symm {d : ℕ} {x y : Fin d → ℕ} (h : kSim 2 x y) : kSim 2 y x := by
  rw [kSim_two_iff] at h ⊢
  rcases h with rfl | ⟨i, hi⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i, by rw [max_comm, min_comm]; exact hi⟩

lemma kSim_two_of_int_diff {d : ℕ} {x y : Fin d → ℕ} (i : Fin d)
    (h : (y i : ℤ) - (x i : ℤ) = 1 ∨ (y i : ℤ) - (x i : ℤ) = -1) : kSim 2 x y := by
  rw [kSim_two_iff]
  exact Or.inr ⟨i, by omega⟩

/-! ### Permutation invariance, base box `B(1)`, and Zhu's 2-ary expansion -/

/-- Good boxes are invariant under coordinate permutations. -/
lemma isGoodBox_reindex {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) {ns : Fin d₂ → ℕ}
    (h : IsGoodBox ns) : IsGoodBox (ns ∘ e) := by
  classical
  rcases h with ⟨S, hcard, hbdry, hsim⟩
  have hd : d₁ = d₂ := Fintype.card_fin d₁ ▸ Fintype.card_fin d₂ ▸ Fintype.card_congr e
  let f : (Fin d₂ → ℕ) → (Fin d₁ → ℕ) := fun x => x ∘ e
  have hf_inj : Function.Injective f := fun x y hxy => funext fun j => by
    have := congrFun hxy (e.symm j)
    simpa [f] using this
  refine ⟨S.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf_inj, hcard, hd]
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rcases hbdry x hx with ⟨hxbox, i, hib⟩
    exact ⟨fun j => hxbox (e j), e.symm i, by simpa [f] using hib⟩
  · intro y₁ hy₁ y₂ hy₂
    rcases Finset.mem_image.mp hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨x₂, hx₂, rfl⟩
    rcases kSim_two_iff.mp (hsim x₁ hx₁ x₂ hx₂) with rfl | ⟨i, hi⟩
    · exact kSim_two_iff.mpr (Or.inl rfl)
    · exact kSim_two_iff.mpr (Or.inr ⟨e.symm i, by simpa [f] using hi⟩)

/-- The 1-dimensional box `B(1)` is good (with skeleton `{![1], ![2]}`). -/
lemma isGoodBox_one : IsGoodBox (fun _ : Fin 1 => 1) := by
  classical
  let x₁ : Fin 1 → ℕ := fun _ => 1
  let x₂ : Fin 1 → ℕ := fun _ => 2
  have hne : x₁ ≠ x₂ := fun h => by have := congrFun h 0; simp [x₁, x₂] at this
  refine ⟨{x₁, x₂}, ?_, ?_, ?_⟩
  · rw [Finset.card_pair hne]; rfl
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨fun _ => by simp [x₁], 0, kBdry1_two_iff.mpr (by simp [x₁])⟩
    · exact ⟨fun _ => by simp [x₂], 0, kBdry1_two_iff.mpr (by simp [x₂])⟩
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact kSim_two_iff.mpr (Or.inl rfl)
    · exact kSim_two_iff.mpr (Or.inr ⟨0, by simp [x₁, x₂]⟩)
    · exact kSim_two_iff.mpr (Or.inr ⟨0, by simp [x₁, x₂]⟩)
    · exact kSim_two_iff.mpr (Or.inl rfl)

/-- Zhu's `1 → 2` expansion `(m; m + 1, 2m)` via `ψ(s, 0) = (s, 2s)`, `ψ(s, 1) = (s + 2, 2s - 1)`. -/
lemma zhu_two_expansion (m : ℕ) (hm : 1 ≤ m) :
    IsExpansion m (fun i : Fin 2 => if i.1 = 0 then m + 1 else 2 * m) := by
  let as : Fin 2 → ℕ := fun i => if i.1 = 0 then m + 1 else 2 * m
  let ψ : {s : ℕ // 1 ≤ s ∧ s ≤ 2 * m} × Fin (2 ^ (2 - 1)) → (Fin 2 → ℕ) :=
    fun p i =>
      if p.2.1 = 0 then (if i.1 = 0 then p.1.1 else 2 * p.1.1)
      else (if i.1 = 0 then p.1.1 + 2 else 2 * p.1.1 - 1)
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · -- Injectivity
    rintro ⟨⟨s₁, hs₁⟩, j₁⟩ ⟨⟨s₂, hs₂⟩, j₂⟩ heq
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    dsimp only [ψ] at h0 h1
    simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at h0 h1
    have hj1 : j₁.1 = 0 ∨ j₁.1 = 1 := by omega
    have hj2 : j₂.1 = 0 ∨ j₂.1 = 1 := by omega
    rcases hj1 with h10 | h11 <;> rcases hj2 with h20 | h21
    · simp only [h10, h20, ↓reduceIte] at h0 h1
      exact Prod.ext (Subtype.ext h0) (Fin.ext (h10.trans h20.symm))
    · simp only [h10, h21, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at h1
      omega
    · simp only [h11, h20, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at h1
      omega
    · simp only [h11, h21, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at h0
      exact Prod.ext (Subtype.ext (Nat.add_right_cancel h0)) (Fin.ext (h11.trans h21.symm))
  · -- Range in `kBox 2 as`
    rintro ⟨⟨s, hs1, hs2⟩, j⟩ i
    dsimp only [ψ, as]
    split_ifs <;> omega
  · -- Boundary preservation
    rintro ⟨s, hs1, hs2⟩ j hbdry
    have hbox : ψ (⟨s, hs1, hs2⟩, j) ∈ kBox 2 as := fun i => by
      dsimp only [ψ, as]; split_ifs <;> omega
    refine ⟨hbox, ?_⟩
    rcases (kBdry1_two_iff.mp hbdry).2.2 with rfl | rfl
    · by_cases hj : j.1 = 0
      · exact ⟨0, kBdry1_two_iff.mpr (by dsimp only [ψ, as]; simp [hj]; omega)⟩
      · exact ⟨1, kBdry1_two_iff.mpr (by dsimp only [ψ, as]; simp [hj]; omega)⟩
    · by_cases hj : j.1 = 0
      · exact ⟨1, kBdry1_two_iff.mpr (by dsimp only [ψ, as]; simp [hj]; omega)⟩
      · exact ⟨0, kBdry1_two_iff.mpr (by dsimp only [ψ, as]; simp [hj]; omega)⟩
  · -- Pairwise separation
    rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ j₁ j₂ hsim
    dsimp only at hsim
    rw [kSim1_two_iff_int, abs_le] at hsim
    by_cases h1 : j₁.1 = 0 <;> by_cases h2 : j₂.1 = 0
    · by_cases hs : s₁ = s₂
      · exact kSim_two_iff.mpr (Or.inl (funext fun i => by
          dsimp only [ψ]; simp [h1, h2, hs]))
      · exact kSim_two_iff.mpr (Or.inr ⟨0, by dsimp only [ψ]; simp [h1, h2]; omega⟩)
    · by_cases hs : s₂ + 1 = s₁
      · exact kSim_two_iff.mpr (Or.inr ⟨0, by dsimp only [ψ]; simp [h1, h2]; omega⟩)
      · exact kSim_two_iff.mpr (Or.inr ⟨1, by dsimp only [ψ]; simp [h1, h2]; omega⟩)
    · by_cases hs : s₁ + 1 = s₂
      · exact kSim_two_iff.mpr (Or.inr ⟨0, by dsimp only [ψ]; simp [h1, h2]; omega⟩)
      · exact kSim_two_iff.mpr (Or.inr ⟨1, by dsimp only [ψ]; simp [h1, h2]; omega⟩)
    · by_cases hs : s₁ = s₂
      · exact kSim_two_iff.mpr (Or.inl (funext fun i => by
          dsimp only [ψ]; simp [h1, h2, hs]))
      · exact kSim_two_iff.mpr (Or.inr ⟨0, by dsimp only [ψ]; simp [h1, h2]; omega⟩)

end ZhuProof

/-- **Lemma 2.2** (`lem:comp`): composition of a good box with a `1 → k` expansion. -/
theorem lem_comp : stmt_lem_comp := by
  classical
  intro r k ns as hk _hns _has ⟨S, hScard, hSbdry, hSsim⟩ ⟨ψ, hψinj, hψbox, hψbdry, hψsim⟩
  let pre : Fin r → ℕ := fun i => ns i.castSucc
  have hS_last : ∀ x ∈ S, 1 ≤ x (Fin.last r) ∧ x (Fin.last r) ≤ 2 * ns (Fin.last r) :=
    fun x hx => (hSbdry x hx).1 (Fin.last r)
  let mkPt : {x // x ∈ S} × Fin (2 ^ (k - 1)) → (Fin (r + k) → ℕ) :=
    fun p => Fin.append (fun i : Fin r => p.1.1 i.castSucc)
      (ψ (⟨p.1.1 (Fin.last r), hS_last p.1.1 p.1.2⟩, p.2))
  have hmk_inj : Function.Injective mkPt := by
    rintro ⟨⟨x, hx⟩, i⟩ ⟨⟨y, hy⟩, j⟩ heq
    have hleft : (fun a : Fin r => x a.castSucc) = (fun a : Fin r => y a.castSucc) := funext fun a => by
      have := congrFun heq (Fin.castAdd k a)
      simpa only [mkPt, Fin.append_left] using this
    have hright : ψ (⟨x (Fin.last r), hS_last x hx⟩, i) = ψ (⟨y (Fin.last r), hS_last y hy⟩, j) :=
      funext fun b => by
        have := congrFun heq (Fin.natAdd r b)
        simpa only [mkPt, Fin.append_right] using this
    have hpair := hψinj hright
    have hlast : x (Fin.last r) = y (Fin.last r) := congrArg (fun z => z.1.1) hpair
    have hij : i = j := congrArg Prod.snd hpair
    have hxy : x = y := funext fun a =>
      Fin.lastCases hlast (fun a' => congrFun hleft a') a
    exact Prod.ext (Subtype.ext hxy) hij
  let S' : Finset (Fin (r + k) → ℕ) :=
    (S.attach ×ˢ (Finset.univ : Finset (Fin (2 ^ (k - 1))))).image mkPt
  refine ⟨S', ?_, ?_, ?_⟩
  · -- Cardinality `2^(r+k)`
    rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_product, Finset.card_attach,
      hScard, Finset.card_univ, Fintype.card_fin, ← pow_add]
    congr 1
    omega
  · -- Boundary inclusion `S' ⊆ kBdry 2 (Fin.append pre as)`
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨⟨x, hx⟩, i⟩, _, rfl⟩
    have hxbdry := hSbdry x hx
    have hbox : mkPt (⟨x, hx⟩, i) ∈ kBox 2 (Fin.append pre as) := by
      intro idx
      refine Fin.addCases (fun a => ?_) (fun b => ?_) idx
      · simp only [mkPt, Fin.append_left, pre]
        exact hxbdry.1 a.castSucc
      · simp only [mkPt, Fin.append_right]
        exact hψbox (⟨x (Fin.last r), hS_last x hx⟩, i) b
    refine ⟨hbox, ?_⟩
    rcases hxbdry.2 with ⟨idx, hidx⟩
    refine Fin.lastCases (motive := fun idx => x idx ∈ kBdry1 2 (ns idx) → _) ?_ (fun a ha => ?_) idx hidx
    · intro hlast
      obtain ⟨_, b, hb⟩ := hψbdry ⟨x (Fin.last r), hS_last x hx⟩ i hlast
      exact ⟨Fin.natAdd r b, by simpa only [mkPt, Fin.append_right] using hb⟩
    · exact ⟨Fin.castAdd k a, by simpa only [mkPt, Fin.append_left, pre] using ha⟩
  · -- Pairwise separation
    intro z₁ hz₁ z₂ hz₂
    rcases Finset.mem_image.mp hz₁ with ⟨⟨⟨x, hx⟩, i⟩, _, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨⟨⟨y, hy⟩, j⟩, _, rfl⟩
    by_cases hpre : ∃ a : Fin r, max (x a.castSucc) (y a.castSucc) - min (x a.castSucc) (y a.castSucc) = 1
    · rcases hpre with ⟨a, ha⟩
      exact ZhuProof.kSim_two_iff.mpr (Or.inr ⟨Fin.castAdd k a, by
        simpa only [mkPt, Fin.append_left] using ha⟩)
    · have hsim_last : kSim1 2 (x (Fin.last r)) (y (Fin.last r)) := by
        rcases ZhuProof.kSim_two_iff.mp (hSsim x hx y hy) with rfl | ⟨idx, hidx⟩
        · exact ZhuProof.kSim1_two_iff.mpr (Or.inl rfl)
        · refine Fin.lastCases
            (motive := fun idx => max (x idx) (y idx) - min (x idx) (y idx) = 1 → _)
            (fun h => ZhuProof.kSim1_two_iff.mpr (Or.inr h))
            (fun a ha => (hpre ⟨a, ha⟩).elim) idx hidx
      have hψs := hψsim ⟨x (Fin.last r), hS_last x hx⟩ ⟨y (Fin.last r), hS_last y hy⟩ i j hsim_last
      rcases ZhuProof.kSim_two_iff.mp hψs with hψeq | ⟨b, hb⟩
      · have hpair := hψinj hψeq
        have hlast : x (Fin.last r) = y (Fin.last r) := congrArg (fun z => z.1.1) hpair
        have hij : i = j := congrArg Prod.snd hpair
        have hxy : x = y := by
          rcases ZhuProof.kSim_two_iff.mp (hSsim x hx y hy) with rfl | ⟨idx, hidx⟩
          · rfl
          · refine Fin.lastCases
              (motive := fun idx => max (x idx) (y idx) - min (x idx) (y idx) = 1 → _)
              (fun h => by omega)
              (fun a ha => (hpre ⟨a, ha⟩).elim) idx hidx
        subst hxy hij
        exact ZhuProof.kSim_two_iff.mpr (Or.inl rfl)
      · exact ZhuProof.kSim_two_iff.mpr (Or.inr ⟨Fin.natAdd r b, by
          simpa only [mkPt, Fin.append_right] using hb⟩)

end GoodBox
