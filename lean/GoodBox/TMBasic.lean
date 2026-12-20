import GoodBox.Spec

/-!
# Section 6: Basic Thue–Morse word, substitution, and lexicographic lemmas

Establishes foundational properties shared by Lemma 6.1 and Theorem 6.2:
* `tmBit` recurrence identities (`tmBit_two_mul`, `tmBit_two_mul_add_one`, `tmBit_add_pow`);
* the Thue–Morse substitution `tmSub` (`0 ↦ 01, 1 ↦ 10`), injectivity, commutation with
  complementation and even shifts, and `tmWord (k + 1) = tmSub (tmWord k)`;
* `tmWord` prefix values and anti-periodicity (`wordShift_tmWord_anti`);
* strict lexicographic order `rayLexLt` and monotonicity of `tmSub`.
-/

namespace GoodBox

namespace TMProof

/-! ### Basic properties of `tmBit`, `tmSub`, and `tmWord` -/

theorem tmBit_zero : tmBit 0 = false := by decide

theorem tmBit_one : tmBit 1 = true := by decide

theorem tmBit_two : tmBit 2 = true := by decide

theorem tmBit_three : tmBit 3 = false := by decide

theorem tmBit_four : tmBit 4 = true := by decide

theorem tmBit_five : tmBit 5 = false := by decide

theorem tmBit_six : tmBit 6 = false := by decide

theorem tmBit_two_mul (n : ℕ) : tmBit (2 * n) = tmBit n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · unfold tmBit
    rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * n)]
    have hmod : 2 * n % 2 = 0 := by omega
    have hdiv : 2 * n / 2 = n := by omega
    rw [hmod, hdiv, List.sum_cons, zero_add]

theorem tmBit_two_mul_add_one (n : ℕ) : tmBit (2 * n + 1) = !(tmBit n) := by
  unfold tmBit
  rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * n + 1)]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hmod, hdiv, List.sum_cons]
  generalize (Nat.digits 2 n).sum = s
  rcases Nat.mod_two_eq_zero_or_one s with hs | hs
  · have h1 : (1 + s) % 2 = 1 := by omega
    simp [hs, h1]
  · have h1 : (1 + s) % 2 = 0 := by omega
    simp [hs, h1]

theorem tmBit_add_pow : ∀ (k n : ℕ), n < 2 ^ k → tmBit (n + 2 ^ k) = !(tmBit n)
  | 0, n, hn => by
      have hn0 : n = 0 := by omega
      subst hn0; decide
  | k + 1, n, hn => by
      have hdiv : n / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
        omega
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · have heq : n = 2 * (n / 2) := by omega
        have heq2 : n + 2 ^ (k + 1) = 2 * (n / 2 + 2 ^ k) := by rw [pow_succ']; omega
        rw [heq2, tmBit_two_mul, tmBit_add_pow k (n / 2) hdiv]
        conv_rhs => rw [heq, tmBit_two_mul]
      · have heq : n = 2 * (n / 2) + 1 := by omega
        have heq2 : n + 2 ^ (k + 1) = 2 * (n / 2 + 2 ^ k) + 1 := by rw [pow_succ']; omega
        rw [heq2, tmBit_two_mul_add_one, tmBit_add_pow k (n / 2) hdiv]
        conv_rhs => rw [heq, tmBit_two_mul_add_one]

/-- The Thue–Morse substitution `μ(0) = 01`, `μ(1) = 10` on bi-infinite words `ℤ → Bool`. -/
def tmSub (V : ℤ → Bool) : ℤ → Bool :=
  fun i => if i % 2 = 0 then V (i / 2) else !(V (i / 2))

theorem tmSub_two_mul (V : ℤ → Bool) (i : ℤ) : tmSub V (2 * i) = V i := by
  unfold tmSub
  have h1 : (2 * i) % 2 = 0 := by omega
  have h2 : (2 * i) / 2 = i := by omega
  rw [ite_eq_left h1, h2]

theorem tmSub_two_mul_add_one (V : ℤ → Bool) (i : ℤ) : tmSub V (2 * i + 1) = !(V i) := by
  unfold tmSub
  have h1 : (2 * i + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  rw [ite_eq_right h1, h2]

theorem tmSub_injective : Function.Injective tmSub := by
  intro V₁ V₂ h
  ext i
  have := congrFun h (2 * i)
  rwa [tmSub_two_mul, tmSub_two_mul] at this

theorem tmSub_wordComp (V : ℤ → Bool) : tmSub (wordComp V) = wordComp (tmSub V) := by
  ext i
  unfold tmSub wordComp
  dsimp only
  split_ifs <;> rfl

theorem wordShift_tmSub (V : ℤ → Bool) (j : ℤ) :
    wordShift (tmSub V) (2 * j) = tmSub (wordShift V j) := by
  ext i
  unfold wordShift tmSub
  have hmod : (i + 2 * j) % 2 = i % 2 := by omega
  have hdiv : (i + 2 * j) / 2 = i / 2 + j := by omega
  rw [hmod, hdiv]

theorem wordShift_add (W : ℤ → Bool) (a b : ℤ) :
    wordShift (wordShift W a) b = wordShift W (a + b) := by
  ext i; unfold wordShift; congr 1; ring

theorem wordShift_comp (W : ℤ → Bool) (j : ℤ) :
    wordShift (wordComp W) j = wordComp (wordShift W j) := rfl

theorem wordComp_invol (W : ℤ → Bool) : wordComp (wordComp W) = W := by
  ext i; exact Bool.not_not (W i)

theorem tmWord_zero (i : ℤ) : tmWord 0 i = decide (i % 2 = 1) := by
  unfold tmWord
  have h2 : (2 : ℤ) * (2 ^ 0 : ℤ) = 2 := by norm_num
  rw [h2]
  have hr : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases hr with h | h <;> simp [h, tmBit_zero]

theorem tmWord_succ (k : ℕ) : tmWord (k + 1) = tmSub (tmWord k) := by
  ext i
  unfold tmWord tmSub
  dsimp only
  set d : ℕ := 2 ^ k
  have hd : 0 < d := Nat.two_pow_pos k
  have hpow : (2 ^ (k + 1) : ℤ) = 2 * (d : ℤ) := by
    change (2 ^ (k + 1) : ℤ) = 2 * (2 ^ k : ℤ); rw [pow_succ']
  have hpow_nat : 2 ^ (k + 1) = 2 * d := by rw [pow_succ']
  have h2d : 0 < (2 * (d : ℤ)) := by omega
  have h4d : 0 < (2 * (2 * (d : ℤ))) := by omega
  set m' : ℕ := ((i / 2) % (2 * (2 ^ k : ℤ))).toNat
  set m : ℕ := (i % (2 * (2 ^ (k + 1) : ℤ))).toNat
  have h2d_eq : (2 * (2 ^ k : ℤ)) = 2 * (d : ℤ) := by push_cast [d]; rfl
  have hm'_lt : m' < 2 * d := by
    have h1 := Int.emod_nonneg (i / 2) (ne_of_gt h2d)
    have h2 := Int.emod_lt_of_pos (i / 2) h2d
    dsimp only [m']; rw [h2d_eq]; omega
  have hm_eq : (m : ℤ) = 2 * (m' : ℤ) + i % 2 := by
    have h1 := Int.emod_nonneg (i / 2) (ne_of_gt h2d)
    have h2 := Int.emod_lt_of_pos (i / 2) h2d
    have h3 : 0 ≤ i % (4 * (d : ℤ)) := Int.emod_nonneg i (by omega)
    have hm_val : (m : ℤ) = i % (4 * (d : ℤ)) := by
      dsimp only [m]; rw [hpow]
      have : 2 * (2 * (d : ℤ)) = 4 * (d : ℤ) := by ring
      rw [this]; exact Int.toNat_of_nonneg h3
    have hm'_val : (m' : ℤ) = (i / 2) % (2 * (d : ℤ)) := by
      dsimp only [m']; rw [h2d_eq]; exact Int.toNat_of_nonneg h1
    rw [hm_val, hm'_val]
    have hq : i = 2 * (i / 2) + i % 2 := (Int.mul_ediv_add_emod i 2).symm
    have hq2 : i / 2 = (2 * (d : ℤ)) * ((i / 2) / (2 * (d : ℤ))) + (i / 2) % (2 * (d : ℤ)) :=
      (Int.mul_ediv_add_emod (i / 2) (2 * (d : ℤ))).symm
    have hi_decomp : i = (4 * (d : ℤ)) * ((i / 2) / (2 * (d : ℤ))) +
        (2 * ((i / 2) % (2 * (d : ℤ))) + i % 2) := by linarith
    have hrem_lo : 0 ≤ 2 * ((i / 2) % (2 * (d : ℤ))) + i % 2 := by omega
    have hrem_hi : 2 * ((i / 2) % (2 * (d : ℤ))) + i % 2 < 4 * (d : ℤ) := by omega
    conv_lhs => rw [hi_decomp, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hrem_lo hrem_hi]
  have hi2 : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases hi2 with h0 | h1
  · rw [ite_eq_left h0]
    have hm2 : m = 2 * m' := by omega
    by_cases hmd : m' < d
    · have hm_lt : m < 2 ^ (k + 1) := by omega
      rw [ite_eq_left hm_lt, ite_eq_left hmd, hm2, tmBit_two_mul]
    · have hm_ge : ¬ m < 2 ^ (k + 1) := by omega
      have hsub : m - 2 ^ (k + 1) = 2 * (m' - d) := by omega
      rw [ite_eq_right hm_ge, ite_eq_right hmd, hsub, tmBit_two_mul]
  · rw [ite_eq_right (by omega : i % 2 ≠ 0)]
    have hm2 : m = 2 * m' + 1 := by omega
    by_cases hmd : m' < d
    · have hm_lt : m < 2 ^ (k + 1) := by omega
      rw [ite_eq_left hm_lt, ite_eq_left hmd, hm2, tmBit_two_mul_add_one]
    · have hm_ge : ¬ m < 2 ^ (k + 1) := by omega
      have hsub : m - 2 ^ (k + 1) = 2 * (m' - d) + 1 := by omega
      rw [ite_eq_right hm_ge, ite_eq_right hmd, hsub, tmBit_two_mul_add_one]

theorem tmWord_nat (k n : ℕ) (hn : n < 2 ^ k) : tmWord k (n : ℤ) = tmBit n := by
  unfold tmWord
  dsimp only
  have hlt : (n : ℤ) < 2 * (2 ^ k : ℤ) := by exact_mod_cast (show n < 2 * 2 ^ k by omega)
  rw [Int.emod_eq_of_lt (Nat.cast_nonneg n) hlt, Int.toNat_natCast, ite_eq_left hn]

theorem tmWord_nat_add (k n : ℕ) (hn : n < 2 ^ k) :
    tmWord k ((n + 2 ^ k : ℕ) : ℤ) = !(tmBit n) := by
  unfold tmWord
  dsimp only
  have hlt : ((n + 2 ^ k : ℕ) : ℤ) < 2 * (2 ^ k : ℤ) := by
    exact_mod_cast (show n + 2 ^ k < 2 * 2 ^ k by omega)
  rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt, Int.toNat_natCast,
    ite_eq_right (by omega : ¬ n + 2 ^ k < 2 ^ k), Nat.add_sub_cancel]

theorem wordShift_tmWord_anti (k : ℕ) :
    wordShift (tmWord k) (2 ^ k : ℤ) = wordComp (tmWord k) := by
  induction k with
  | zero =>
    ext i
    unfold wordShift wordComp
    rw [tmWord_zero, tmWord_zero]
    have : (i + 1) % 2 = 1 ↔ i % 2 ≠ 1 := by omega
    cases h : decide (i % 2 = 1) <;> simp_all
  | succ k ih =>
    have hpow : (2 ^ (k + 1) : ℤ) = 2 * (2 ^ k : ℤ) := by rw [pow_succ']
    rw [tmWord_succ, hpow, wordShift_tmSub, ih, tmSub_wordComp]

theorem tmWord_prefix_one (k : ℕ) (hk : 1 ≤ k) :
    tmWord k 0 = false ∧ tmWord k 1 = true ∧ tmWord k 2 = true ∧ tmWord k 3 = false := by
  have h2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  refine ⟨by rw [show (0 : ℤ) = (0 : ℕ) by rfl, tmWord_nat k 0 (by omega)]; exact tmBit_zero,
    by rw [show (1 : ℤ) = (1 : ℕ) by rfl, tmWord_nat k 1 (by omega)]; exact tmBit_one, ?_, ?_⟩
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [show (2 : ℤ) = ((0 + 2 ^ 1 : ℕ) : ℤ) by norm_num, tmWord_nat_add 1 0 (by omega)]
      decide
    · have h4 : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
      rw [show (2 : ℤ) = (2 : ℕ) by rfl, tmWord_nat k 2 (by omega)]; exact tmBit_two
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [show (3 : ℤ) = ((1 + 2 ^ 1 : ℕ) : ℤ) by norm_num, tmWord_nat_add 1 1 (by omega)]
      decide
    · have h4 : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
      rw [show (3 : ℤ) = (3 : ℕ) by rfl, tmWord_nat k 3 (by omega)]; exact tmBit_three

theorem tmWord_prefix_ge_two (k : ℕ) (hk : 2 ≤ k) :
    tmWord k 4 = true ∧ tmWord k 5 = false ∧ tmWord k 6 = false := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · refine ⟨by rw [show (4 : ℤ) = ((0 + 2 ^ 2 : ℕ) : ℤ) by norm_num,
        tmWord_nat_add 2 0 (by omega)]; decide,
      by rw [show (5 : ℤ) = ((1 + 2 ^ 2 : ℕ) : ℤ) by norm_num,
        tmWord_nat_add 2 1 (by omega)]; decide,
      by rw [show (6 : ℤ) = ((2 + 2 ^ 2 : ℕ) : ℤ) by norm_num,
        tmWord_nat_add 2 2 (by omega)]; decide⟩
  · have h8 : 8 ≤ 2 ^ k := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
    exact ⟨by rw [show (4 : ℤ) = (4 : ℕ) by rfl, tmWord_nat k 4 (by omega)]; exact tmBit_four,
      by rw [show (5 : ℤ) = (5 : ℕ) by rfl, tmWord_nat k 5 (by omega)]; exact tmBit_five,
      by rw [show (6 : ℤ) = (6 : ℕ) by rfl, tmWord_nat k 6 (by omega)]; exact tmBit_six⟩

theorem tmWord_one_four : tmWord 1 4 = false := by
  unfold tmWord; decide

/-! ### Lexicographic order `rayLexLt` and `rayLexLe` -/

/-- Strict lexicographic order `<_lex` on right-infinite rays. -/
def rayLexLt (W₁ W₂ : ℤ → Bool) : Prop :=
  ∃ n : ℕ, (∀ m : ℕ, m < n → W₁ m = W₂ m) ∧ W₁ n = false ∧ W₂ n = true

theorem not_rayLexLe_iff {W₁ W₂ : ℤ → Bool} : ¬ rayLexLe W₁ W₂ ↔ rayLexLt W₂ W₁ := by
  classical
  constructor
  · intro h
    have hex : ∃ n : ℕ, W₁ n ≠ W₂ n := by
      by_contra hall
      push Not at hall
      exact h (Or.inl hall)
    let n := Nat.find hex
    have hne : W₁ n ≠ W₂ n := Nat.find_spec hex
    have hmin : ∀ m < n, W₁ m = W₂ m := fun m hm => by
      by_contra h'
      exact Nat.find_min hex hm h'
    cases h1 : W₁ n <;> cases h2 : W₂ n
    · exact absurd (h1.trans h2.symm) hne
    · exact absurd (Or.inr ⟨n, hmin, h1, h2⟩) h
    · exact ⟨n, fun m hm => (hmin m hm).symm, h2, h1⟩
    · exact absurd (h1.trans h2.symm) hne
  · rintro ⟨n, hmin, h2, h1⟩ (heq | ⟨n', hmin', h1', h2'⟩)
    · have := heq n; rw [h1, h2] at this; exact Bool.noConfusion this
    · rcases lt_trichotomy n n' with hlt | rfl | hgt
      · have := hmin' n hlt; rw [h1, h2] at this; exact Bool.noConfusion this
      · rw [h1] at h1'; exact Bool.noConfusion h1'
      · have := hmin n' hgt; rw [h1', h2'] at this; exact Bool.noConfusion this

theorem rayLexLe_tmSub {V₁ V₂ : ℤ → Bool} (h : rayLexLe V₁ V₂) :
    rayLexLe (tmSub V₁) (tmSub V₂) := by
  rcases h with heq | ⟨n, hmin, h1, h2⟩
  · left
    intro m
    rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hmq : (m : ℤ) = 2 * (q : ℤ) := by omega
      rw [hmq, tmSub_two_mul, tmSub_two_mul, heq q]
    · have hmq : (m : ℤ) = 2 * (q : ℤ) + 1 := by omega
      rw [hmq, tmSub_two_mul_add_one, tmSub_two_mul_add_one, heq q]
  · right
    refine ⟨2 * n, fun m hm => ?_, ?_, ?_⟩
    · rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hmq : (m : ℤ) = 2 * (q : ℤ) := by omega
        rw [hmq, tmSub_two_mul, tmSub_two_mul, hmin q (by omega)]
      · have hmq : (m : ℤ) = 2 * (q : ℤ) + 1 := by omega
        rw [hmq, tmSub_two_mul_add_one, tmSub_two_mul_add_one, hmin q (by omega)]
    · rw [Nat.cast_mul, Nat.cast_ofNat, tmSub_two_mul, h1]
    · rw [Nat.cast_mul, Nat.cast_ofNat, tmSub_two_mul, h2]

theorem not_rayLexLt_of_prefix {W₁ W₂ : ℤ → Bool} {n : ℕ}
    (heq : ∀ m < n, W₁ m = W₂ m) (h1 : W₁ n = true) (h2 : W₂ n = false) :
    ¬ rayLexLt W₁ W₂ := by
  rintro ⟨n', hmin', h1', h2'⟩
  rcases lt_trichotomy n n' with hlt | rfl | hgt
  · have := hmin' n hlt; rw [h1, h2] at this; exact Bool.noConfusion this
  · rw [h1] at h1'; exact Bool.noConfusion h1'
  · have := heq n' hgt; rw [h1', h2'] at this; exact Bool.noConfusion this

end TMProof

end GoodBox
