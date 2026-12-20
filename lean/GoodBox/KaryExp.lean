import GoodBox.KaryLink

/-!
# Proposition 4.5 and `k`-ary expansion composition

This file proves:
- `GoodBox.prop_kary_exp` (Proposition 4.5): `ψ(s, j) = (s + k * j, k * s - j)` is a `k`-ary
  `(m; m + k - 1, k * m)`-expansion for all `k ≥ 2`, `m ≥ 1`.
- Reindexing (`isKGoodBox_reindex`), base `1`-dimensional `k`-good box (`isKGoodBox_one`), and
  composition of a `k`-good box with a `k`-ary expansion (`isKGoodBox_comp_exp`).
-/

namespace GoodBox
namespace KaryProof

/-! ### 1. Composition, reindexing, and base box for `k`-good boxes -/

/-- Reindexing coordinates along an equivalence preserves `IsKGoodBox`. -/
lemma isKGoodBox_reindex {k d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) (ns : Fin d₂ → ℕ)
    (hgood : IsKGoodBox k ns) : IsKGoodBox k (ns ∘ e) := by
  classical
  rcases hgood with ⟨S, hScard, hSbdry, hSsim⟩
  have hdeq : d₁ = d₂ := by
    have := Fintype.card_congr e; simpa using this
  let F : (Fin d₂ → ℕ) → (Fin d₁ → ℕ) := fun x => x ∘ e
  have hF_inj : Function.Injective F := fun x y hxy => by
    ext j
    have := congrFun hxy (e.symm j)
    simpa [F] using this
  refine ⟨S.image F, by rw [Finset.card_image_of_injective _ hF_inj, hScard, hdeq], ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rcases hSbdry x hx with ⟨hxbox, j, hxj⟩
    exact ⟨fun i => hxbox (e i), e.symm j, by simpa [F] using hxj⟩
  · intro y₁ hy₁ y₂ hy₂
    rcases Finset.mem_image.mp hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨x₂, hx₂, rfl⟩
    rcases hSsim x₁ hx₁ x₂ hx₂ with rfl | ⟨j, hne, hsim⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨e.symm j, by simpa [F] using hne, by simpa [F] using hsim⟩

/-- The `1`-dimensional box `B_k(1) = [k]` is `k`-good for every `k ≥ 2`. -/
lemma isKGoodBox_one {k : ℕ} (hk : 2 ≤ k) : IsKGoodBox k (fun _ : Fin 1 => 1) := by
  classical
  let f : Fin k → (Fin 1 → ℕ) := fun j _ => j.1 + 1
  have hf_inj : Function.Injective f := fun a b hab => by
    have := congrFun hab 0
    exact Fin.ext (by simpa [f] using this)
  refine ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hf_inj]; simp, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    refine ⟨fun _ => ⟨by simp [f], by simp [f]⟩, 0, ?_⟩
    refine ⟨by simp [f], by simp [f], ?_⟩
    by_cases hj0 : j.1 = 0
    · left; simp [f, hj0]
    · by_cases hjk : j.1 + 1 = k
      · right; left; simp [f, hjk]
      · right; right
        have hlt : j.1 + 1 < k := by omega
        simp only [f, Nat.mod_eq_of_lt hlt]
        omega
  · intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
    by_cases hab : a = b
    · subst hab; exact Or.inl rfl
    · right
      refine ⟨0, fun heq => hab (Fin.ext (by simpa [f] using heq)), ?_⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · exact kSim1_symm (kSim1_of_sub_range hk (by simp [f]; omega) (by simp [f]; omega))
      · exact kSim1_of_sub_range hk (by simp [f]; omega) (by simp [f]; omega)

/-- Composing a `k`-good box on `Fin (r + 1)` with a `k`-ary `(ns (last r); a, b)`-expansion
produces a `k`-good box on `Fin (r + 2)`. -/
lemma isKGoodBox_comp_exp {k r a b : ℕ} (ns : Fin (r + 1) → ℕ)
    (hgood : IsKGoodBox k ns) (hexp : IsKExpansion k (ns (Fin.last r)) a b) :
    IsKGoodBox k (Fin.snoc (Fin.snoc (fun i : Fin r => ns i.castSucc) a) b) := by
  classical
  rcases hgood with ⟨S, hScard, hSbdry, hSsim⟩
  rcases hexp with ⟨ψ, hψ_box, _, hψ_bdry, hψ_sim⟩
  let ns' : Fin (r + 2) → ℕ := Fin.snoc (Fin.snoc (fun i : Fin r => ns i.castSucc) a) b
  let mkPt : (x : Fin (r + 1) → ℕ) → x ∈ S → Fin k → (Fin (r + 2) → ℕ) :=
    fun x hx j =>
      let p := ψ (⟨x (Fin.last r), (hSbdry x hx).1 (Fin.last r)⟩, j)
      Fin.snoc (Fin.snoc (fun i : Fin r => x i.castSucc) p.1) p.2
  let S' : Finset (Fin (r + 2) → ℕ) :=
    (S.attach ×ˢ (Finset.univ : Finset (Fin k))).image fun q => mkPt q.1.1 q.1.2 q.2
  have hinj : Function.Injective (fun q : {x // x ∈ S} × Fin k => mkPt q.1.1 q.1.2 q.2) := by
    rintro ⟨⟨x₁, hx₁⟩, j₁⟩ ⟨⟨x₂, hx₂⟩, j₂⟩ heq
    have hpre : ∀ i : Fin r, x₁ i.castSucc = x₂ i.castSucc := fun i => by
      have h := congrFun heq i.castSucc.castSucc
      simpa [mkPt, Fin.snoc_castSucc] using h
    have hp1 : (ψ (⟨x₁ (Fin.last r), (hSbdry x₁ hx₁).1 _⟩, j₁)).1 =
        (ψ (⟨x₂ (Fin.last r), (hSbdry x₂ hx₂).1 _⟩, j₂)).1 := by
      have h := congrFun heq (Fin.last r).castSucc
      simpa [mkPt, Fin.snoc_castSucc, Fin.snoc_last] using h
    have hp2 : (ψ (⟨x₁ (Fin.last r), (hSbdry x₁ hx₁).1 _⟩, j₁)).2 =
        (ψ (⟨x₂ (Fin.last r), (hSbdry x₂ hx₂).1 _⟩, j₂)).2 := by
      have h := congrFun heq (Fin.last (r + 1))
      simpa [mkPt, Fin.snoc_last] using h
    have hsim_last : kSim1 k (x₁ (Fin.last r)) (x₂ (Fin.last r)) := by
      rcases hSsim x₁ hx₁ x₂ hx₂ with rfl | ⟨i, hne, hsim⟩
      · exact Or.inl rfl
      · exact Fin.lastCases (fun _ h => h) (fun j hne' _ => absurd (hpre j) hne') i hne hsim
    let s₁ : {s : ℕ // 1 ≤ s ∧ s ≤ k * ns (Fin.last r)} := ⟨x₁ (Fin.last r), (hSbdry x₁ hx₁).1 _⟩
    let s₂ : {s : ℕ // 1 ≤ s ∧ s ≤ k * ns (Fin.last r)} := ⟨x₂ (Fin.last r), (hSbdry x₂ hx₂).1 _⟩
    have heq_arg : (s₁, j₁) = (s₂, j₂) := by
      by_contra hne_arg
      rcases hψ_sim s₁ j₁ s₂ j₂ hne_arg hsim_last with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact h1 hp1
      · exact h2 hp2
    have hlast : x₁ (Fin.last r) = x₂ (Fin.last r) :=
      congrArg (fun p : {s : ℕ // _} × Fin k => p.1.1) heq_arg
    have hj : j₁ = j₂ := congrArg Prod.snd heq_arg
    have hx : x₁ = x₂ := by
      ext i; exact Fin.lastCases hlast hpre i
    exact Prod.ext (Subtype.ext hx) hj
  have hS'card : S'.card = k ^ (r + 2) := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_attach,
      Finset.card_univ, Fintype.card_fin, hScard, ← pow_succ]
  refine ⟨S', hS'card, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨⟨x, hx⟩, j⟩, _, rfl⟩
    set s : {s : ℕ // 1 ≤ s ∧ s ≤ k * ns (Fin.last r)} := ⟨x (Fin.last r), (hSbdry x hx).1 _⟩
    refine ⟨fun idx => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun idx' => Fin.lastCases ?_ (fun i => ?_) idx') idx
      · simpa [mkPt, ns', Fin.snoc_last] using ⟨(hψ_box (s, j)).2.2.1, (hψ_box (s, j)).2.2.2⟩
      · simpa [mkPt, ns', Fin.snoc_castSucc, Fin.snoc_last] using
          ⟨(hψ_box (s, j)).1, (hψ_box (s, j)).2.1⟩
      · simpa [mkPt, ns', Fin.snoc_castSucc] using (hSbdry x hx).1 i.castSucc
    · rcases (hSbdry x hx).2 with ⟨idx, hidx⟩
      refine Fin.lastCases ?_ (fun i hi => ?_) idx hidx
      · intro hlast
        rcases hψ_bdry s j hlast with h1 | h2
        · refine ⟨(Fin.last r).castSucc, ?_⟩
          simpa [mkPt, ns', Fin.snoc_castSucc, Fin.snoc_last] using h1
        · refine ⟨Fin.last (r + 1), ?_⟩
          simpa [mkPt, ns', Fin.snoc_last] using h2
      · refine ⟨i.castSucc.castSucc, ?_⟩
        simpa [mkPt, ns', Fin.snoc_castSucc] using hi
  · intro y₁ hy₁ y₂ hy₂
    rcases Finset.mem_image.mp hy₁ with ⟨⟨⟨x₁, hx₁⟩, j₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨⟨⟨x₂, hx₂⟩, j₂⟩, _, rfl⟩
    by_cases hsame : (⟨x₁, hx₁⟩ : {x // x ∈ S}) = ⟨x₂, hx₂⟩ ∧ j₁ = j₂
    · rcases hsame with ⟨hx, hj⟩
      have hx' : x₁ = x₂ := congrArg Subtype.val hx
      subst hx'; subst hj; exact Or.inl rfl
    · right
      rcases hSsim x₁ hx₁ x₂ hx₂ with heqx | ⟨idx, hne, hsim⟩
      · subst heqx
        have hj : j₁ ≠ j₂ := fun h => hsame ⟨rfl, h⟩
        let s₁ : {s : ℕ // 1 ≤ s ∧ s ≤ k * ns (Fin.last r)} := ⟨x₁ (Fin.last r), (hSbdry x₁ hx₁).1 _⟩
        have hne_arg : (s₁, j₁) ≠ (s₁, j₂) := fun h => hj (congrArg Prod.snd h)
        rcases hψ_sim s₁ j₁ s₁ j₂ hne_arg (Or.inl rfl) with ⟨h1, hs1⟩ | ⟨h2, hs2⟩
        · refine ⟨(Fin.last r).castSucc, ?_⟩
          simpa [mkPt, Fin.snoc_castSucc, Fin.snoc_last] using ⟨h1, hs1⟩
        · refine ⟨Fin.last (r + 1), ?_⟩
          simpa [mkPt, Fin.snoc_last] using ⟨h2, hs2⟩
      · refine Fin.lastCases ?_ (fun i hi hsi => ?_) idx hne hsim
        · intro hne_last hsim_last
          let s₁ : {s : ℕ // 1 ≤ s ∧ s ≤ k * ns (Fin.last r)} :=
            ⟨x₁ (Fin.last r), (hSbdry x₁ hx₁).1 _⟩
          let s₂ : {s : ℕ // 1 ≤ s ∧ s ≤ k * ns (Fin.last r)} :=
            ⟨x₂ (Fin.last r), (hSbdry x₂ hx₂).1 _⟩
          have hne_arg : (s₁, j₁) ≠ (s₂, j₂) :=
            fun h => hne_last (congrArg (fun p : {s : ℕ // _} × Fin k => p.1.1) h)
          rcases hψ_sim s₁ j₁ s₂ j₂ hne_arg hsim_last with ⟨h1, hs1⟩ | ⟨h2, hs2⟩
          · refine ⟨(Fin.last r).castSucc, ?_⟩
            simpa [mkPt, Fin.snoc_castSucc, Fin.snoc_last] using ⟨h1, hs1⟩
          · refine ⟨Fin.last (r + 1), ?_⟩
            simpa [mkPt, Fin.snoc_last] using ⟨h2, hs2⟩
        · refine ⟨i.castSucc.castSucc, ?_⟩
          simpa [mkPt, Fin.snoc_castSucc] using ⟨hi, hsi⟩

/-! ### 2. Proposition 4.5 (`prop_kary_exp`) -/

private lemma kary_exp_sep {k s₁ j₁ s₂ j₂ : ℕ} (hk : 2 ≤ k)
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hj₁ : j₁ < k) (hj₂ : j₂ < k)
    (hge : s₂ ≤ s₁) (hne : (s₁, j₁) ≠ (s₂, j₂)) (hsim : kSim1 k s₁ s₂) :
    (s₁ + k * j₁ ≠ s₂ + k * j₂ ∧ kSim1 k (s₁ + k * j₁) (s₂ + k * j₂)) ∨
    (k * s₁ - j₁ ≠ k * s₂ - j₂ ∧ kSim1 k (k * s₁ - j₁) (k * s₂ - j₂)) := by
  have hks₁ : j₁ < k * s₁ := by
    have : k * 1 ≤ k * s₁ := Nat.mul_le_mul_left k hs₁
    omega
  have hks₂ : j₂ < k * s₂ := by
    have : k * 1 ≤ k * s₂ := Nat.mul_le_mul_left k hs₂
    omega
  rcases eq_or_lt_of_le hge with rfl | hlt
  · -- `s₁ = s₂`, so `j₁ ≠ j₂`
    right
    have hjne : j₁ ≠ j₂ := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne hjne with hjl | hjg
    · have hylt : k * s₂ - j₂ < k * s₂ - j₁ := by omega
      exact ⟨hylt.ne', kSim1_of_sub_range hk hylt (by omega)⟩
    · have hylt : k * s₂ - j₁ < k * s₂ - j₂ := by omega
      exact ⟨hylt.ne, kSim1_symm (kSim1_of_sub_range hk hylt (by omega))⟩
  · rcases hsim with h0 | hsep
    · exact absurd h0 hlt.ne'
    · simp only [max_eq_left hlt.le, min_eq_right hlt.le] at hsep
      rcases hsep with h1 | ⟨hr2, hrk⟩
      · -- `s₁ - s₂ = 1`
        rcases lt_trichotomy j₁ j₂ with hjl | rfl | hjg
        · left
          have hxm : s₁ + k * j₁ < s₂ + k * j₂ := by
            have : k * (j₁ + 1) ≤ k * j₂ := Nat.mul_le_mul_left k hjl
            rw [Nat.mul_add, mul_one] at this
            omega
          refine ⟨hxm.ne, Or.inr ?_⟩
          simp only [max_eq_right hxm.le, min_eq_left hxm.le]
          by_cases hk2 : k = 2
          · subst hk2; left; omega
          · right
            have hdiff : s₂ + k * j₂ - (s₁ + k * j₁) = k * (j₂ - j₁ - 1) + (k - 1) := by
              have h1' : k * (j₂ - j₁ - 1) + k = k * (j₂ - j₁) := by
                rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
              have h2' : k * (j₂ - j₁) + k * j₁ = k * j₂ := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hjl.le]
              omega
            rw [hdiff, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            omega
        · left
          have hxm : s₂ + k * j₁ < s₁ + k * j₁ := by omega
          exact ⟨hxm.ne', kSim1_of_sub_range hk hxm (by omega)⟩
        · right
          have hym : k * s₂ - j₂ < k * s₁ - j₁ := by
            have hks : k * s₁ = k * s₂ + k := by
              have : s₁ = s₂ + 1 := by omega
              rw [this, Nat.mul_add, mul_one]
            omega
          have hsub : k * s₁ - j₁ - (k * s₂ - j₂) ≤ k - 1 := by
            have hks : k * s₁ = k * s₂ + k := by
              have : s₁ = s₂ + 1 := by omega
              rw [this, Nat.mul_add, mul_one]
            omega
          exact ⟨hym.ne', kSim1_of_sub_range hk hym hsub⟩
      · -- `2 ≤ (s₁ - s₂) % k ≤ k - 1`
        set q := (s₁ - s₂) / k
        set r := (s₁ - s₂) % k
        have hqr : k * q + r = s₁ - s₂ := Nat.div_add_mod (s₁ - s₂) k
        by_cases hqj : j₂ ≤ q + j₁
        · left
          have hxm : s₂ + k * j₂ < s₁ + k * j₁ := by
            have h1 : k * j₂ ≤ k * (q + j₁) := Nat.mul_le_mul_left k hqj
            rw [Nat.mul_add] at h1
            omega
          refine ⟨hxm.ne', Or.inr ?_⟩
          simp only [max_eq_left hxm.le, min_eq_right hxm.le]
          right
          have hdiff : s₁ + k * j₁ - (s₂ + k * j₂) = k * (q + j₁ - j₂) + r := by
            have h1 : k * (q + j₁ - j₂) + k * j₂ = k * (q + j₁) := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hqj]
            rw [Nat.mul_add] at h1
            omega
          rw [hdiff, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          exact ⟨hr2, hrk⟩
        · have hlt_qj : q + j₁ < j₂ := not_le.mp hqj
          have hjlt : j₁ < j₂ := Nat.lt_of_le_of_lt (Nat.le_add_left j₁ q) hlt_qj
          by_cases hj2 : 2 ≤ j₂ - j₁
          · right
            have hks : k * s₂ < k * s₁ := Nat.mul_lt_mul_of_pos_left hlt (by omega)
            have hym : k * s₂ - j₂ < k * s₁ - j₁ := by omega
            refine ⟨hym.ne', Or.inr ?_⟩
            simp only [max_eq_left hym.le, min_eq_right hym.le]
            right
            have hdiff : k * s₁ - j₁ - (k * s₂ - j₂) = k * (s₁ - s₂) + (j₂ - j₁) := by
              have h1 : k * (s₁ - s₂) + k * s₂ = k * s₁ := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hlt.le]
              omega
            rw [hdiff, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            omega
          · left
            have hj12 : j₂ = j₁ + 1 := by omega
            have hq0 : q = 0 := Nat.eq_zero_of_le_zero (by rw [hj12] at hlt_qj; omega)
            have hsr : s₁ - s₂ = r := by rw [← hqr, hq0, mul_zero, zero_add]
            have hxm : s₁ + k * j₁ < s₂ + k * j₂ := by
              rw [hj12, Nat.mul_add, mul_one]; omega
            have hsub : s₂ + k * j₂ - (s₁ + k * j₁) ≤ k - 1 := by
              rw [hj12, Nat.mul_add, mul_one]; omega
            exact ⟨hxm.ne, kSim1_symm (kSim1_of_sub_range hk hxm hsub)⟩

end KaryProof

open KaryProof

/-- **Proposition 4.5** (`prop:kary-exp`): `ψ(s, j) = (s + k * j, k * s - j)` is a `k`-ary
`(m; m + k - 1, k * m)`-expansion for all `k ≥ 2` and `m ≥ 1`. -/
theorem prop_kary_exp : stmt_prop_kary_exp := by
  intro k m hk hm
  have : NeZero k := ⟨by omega⟩
  let ψ : {s : ℕ // 1 ≤ s ∧ s ≤ k * m} × Fin k → ℕ × ℕ :=
    fun p => (p.1.1 + k * p.2.1, k * p.1.1 - p.2.1)
  have hkm : k * (m + k - 1) = k * m + k * (k - 1) := by
    rw [← Nat.mul_add, show m + (k - 1) = m + k - 1 by omega]
  have hψ_box : ∀ p : {s : ℕ // 1 ≤ s ∧ s ≤ k * m} × Fin k,
      1 ≤ (ψ p).1 ∧ (ψ p).1 ≤ k * (m + k - 1) ∧ 1 ≤ (ψ p).2 ∧ (ψ p).2 ≤ k * (k * m) := by
    rintro ⟨⟨s, hs1, hsm⟩, ⟨j, hj⟩⟩
    have hjle : j ≤ k - 1 := by omega
    have hkj : k * j ≤ k * (k - 1) := Nat.mul_le_mul_left k hjle
    have hks1 : k ≤ k * s := by simpa using Nat.mul_le_mul_left k hs1
    have hksm : k * s ≤ k * (k * m) := Nat.mul_le_mul_left k hsm
    simp only [ψ]
    omega
  refine ⟨ψ, hψ_box, ?_, ?_, ?_⟩
  · -- Mod-`k` bijection `φ(x, j) = (x, -(j : ZMod k))`
    let φ : ZMod k × Fin k → ZMod k × ZMod k := fun q => (q.1, -(q.2.1 : ZMod k))
    have hφ_bij : Function.Bijective φ := by
      refine ⟨fun p₁ p₂ h => ?_, fun ⟨x, y⟩ => ?_⟩
      · have h1 := congrArg Prod.fst h
        have h2 : (p₁.2.1 : ZMod k) = (p₂.2.1 : ZMod k) := neg_inj.mp (congrArg Prod.snd h)
        have h3 := congrArg ZMod.val h2
        rw [ZMod.val_natCast_of_lt p₁.2.2, ZMod.val_natCast_of_lt p₂.2.2] at h3
        exact Prod.ext h1 (Fin.ext h3)
      · refine ⟨(x, ⟨(-y).val, ZMod.val_lt (-y)⟩), ?_⟩
        simp [φ]
    refine ⟨φ, hφ_bij, fun ⟨s, hs1, _⟩ ⟨j, hj⟩ => ?_⟩
    have hks : j ≤ k * s := by
      have : k ≤ k * s := by simpa using Nat.mul_le_mul_left k hs1
      omega
    simp only [ψ, φ]
    refine Prod.ext ?_ ?_
    · push_cast; simp
    · rw [Nat.cast_sub hks]; push_cast; simp
  · -- Boundary preservation
    rintro ⟨s, hs1, hsm⟩ ⟨j, hj⟩ hsbdry
    have hbox := hψ_box (⟨s, hs1, hsm⟩, ⟨j, hj⟩)
    rcases hsbdry with ⟨_, _, hcases⟩
    rcases hcases with rfl | rfl | ⟨hr2, hrk⟩
    · -- `s = 1`
      by_cases hj0 : j = 0
      · left; exact ⟨hbox.1, hbox.2.1, Or.inl (by simp [ψ, hj0])⟩
      · by_cases hjk : j = k - 1
        · right; exact ⟨hbox.2.2.1, hbox.2.2.2, Or.inl (by simp [ψ, hjk]; omega)⟩
        · right
          refine ⟨hbox.2.2.1, hbox.2.2.2, Or.inr (Or.inr ?_)⟩
          simp only [ψ, mul_one]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
    · -- `s = k * m`
      by_cases hj0 : j = 0
      · right; exact ⟨hbox.2.2.1, hbox.2.2.2, Or.inr (Or.inl (by simp [ψ, hj0]))⟩
      · by_cases hjk : j = k - 1
        · left; exact ⟨hbox.1, hbox.2.1, Or.inr (Or.inl (by simp [ψ, hjk, hkm]))⟩
        · right
          refine ⟨hbox.2.2.1, hbox.2.2.2, Or.inr (Or.inr ?_)⟩
          have hkm_pos : 1 ≤ k * m := by
            have : 1 * 1 ≤ k * m := Nat.mul_le_mul (by omega) hm
            omega
          have heq : k * (k * m) - j = k * (k * m - 1) + (k - j) := by
            have h1 : k * (k * m - 1) + k = k * (k * m) := by
              rw [← Nat.mul_add_one, Nat.sub_add_cancel hkm_pos]
            omega
          simp only [ψ, heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : k - j < k)]
          omega
    · -- `2 ≤ s % k ≤ k - 1`
      left
      refine ⟨hbox.1, hbox.2.1, Or.inr (Or.inr ?_)⟩
      simp only [ψ, Nat.add_mul_mod_self_left]
      exact ⟨hr2, hrk⟩
  · -- Separation preservation
    rintro ⟨s₁, hs₁1, _⟩ ⟨j₁, hj₁⟩ ⟨s₂, hs₂1, _⟩ ⟨j₂, hj₂⟩ hne hsim
    have hne' : (s₁, j₁) ≠ (s₂, j₂) := fun h => hne (by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (Subtype.ext h1) (Fin.ext h2))
    rcases le_total s₂ s₁ with hge | hle
    · exact kary_exp_sep hk hs₁1 hs₂1 hj₁ hj₂ hge hne' hsim
    · rcases kary_exp_sep hk hs₂1 hs₁1 hj₂ hj₁ hle hne'.symm (kSim1_symm hsim) with
        ⟨h1, hs1⟩ | ⟨h2, hs2⟩
      · exact Or.inl ⟨h1.symm, kSim1_symm hs1⟩
      · exact Or.inr ⟨h2.symm, kSim1_symm hs2⟩

end GoodBox
