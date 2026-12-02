import OMAReductions.R_oeis_a309581_R1

/-!
# Proof of step H2 of `oeis-a309581.R1`

We show that any prime `p` whose Pell sequence `A000129` modulo `p` has exactly two zeros in one
fundamental period satisfies `p % 8 = 1 ∨ p % 8 = 3`.

Using `α = 1 + √2 ∈ ℤ[√2]`, we have `(α ^ n).im = pell n` and `(α ^ n).re = pell (n + 1) - pell n`.
Reducing modulo an odd prime `p`:
1. The binomial expansion of `(1 + √2) ^ p` yields `(α ^ p).re ≡ 1` and `(α ^ p).im ≡ 2 ^ (p / 2)`
   modulo `p`, giving an explicit period witness (`p - 1` or `2 * (p + 1)`).
2. Let `a` be the rank of apparition (least positive index with `p ∣ pell a`) and
   `c = ((α ^ a).re : ZMod p)`. Norm multiplicativity gives `c ^ 2 = (-1 : ZMod p) ^ a`, while
   `p ∣ pell n ↔ a ∣ n`, `period p = orderOf c * a`, and `zeros p = orderOf c`.
3. Thus `zeros p = 2` forces `c ^ 2 = 1`, hence `2 ∣ a`.
4. For `p = 2`, direct computation gives `period 2 = 2` and `zeros 2 = 1`.
   For `p % 8 = 5`, Euler's criterion gives `α ^ (p + 1) ≡ -1 (mod p)`; writing `m = (p + 1) / 2`
   (which is odd), the equation `((α ^ m).re)^2 + 2 ((α ^ m).im)^2 = -1` and `2 * re * im = 0`
   together with `¬ IsSquare (-2 : ZMod p)` forces `p ∣ pell m`, so `2 ∣ a ∣ m`, contradiction.
   For `p % 8 = 7`, `IsSquare (2 : ZMod p)` gives `p - 1 ∈ periodSet p`, so `4 ∣ 2 * a = period p ∣ p - 1`,
   contradicting `p % 8 = 7`.
-/

namespace OMA.P_oeis_a309581_R1_H2

open OMA.S_oeis_a309581

private def α : ℤ√2 := ⟨1, 1⟩

private def ω : ℤ√2 := ⟨0, 1⟩

private def modEq (p : ℕ) (z w : ℤ√2) : Prop :=
  (z.re : ZMod p) = (w.re : ZMod p) ∧ (z.im : ZMod p) = (w.im : ZMod p)

private lemma modEq_refl (p : ℕ) (z : ℤ√2) : modEq p z z := ⟨rfl, rfl⟩

private lemma modEq_trans {p : ℕ} {a b c : ℤ√2} (h1 : modEq p a b) (h2 : modEq p b c) :
    modEq p a c :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private lemma modEq_mul {p : ℕ} {z₁ w₁ z₂ w₂ : ℤ√2}
    (h1 : modEq p z₁ w₁) (h2 : modEq p z₂ w₂) : modEq p (z₁ * z₂) (w₁ * w₂) := by
  constructor <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, h1.1, h1.2, h2.1, h2.2]

private lemma pell_alpha (n : ℕ) :
    (α ^ n).im = (pell n : ℤ) ∧ (α ^ n).re = (pell (n + 1) : ℤ) - (pell n : ℤ) := by
  induction n with
  | zero =>
    simp [α, pell]
  | succ n ih =>
    rcases ih with ⟨him, hre⟩
    rw [pow_succ]
    have hmul_im : (α ^ n * α).im = (α ^ n).re * 1 + (α ^ n).im * 1 := by
      simp [Zsqrtd.im_mul, α]
    have hmul_re : (α ^ n * α).re = (α ^ n).re * 1 + 2 * (α ^ n).im * 1 := by
      simp [Zsqrtd.re_mul, α]
    have hpell : (pell (n + 2) : ℤ) = 2 * (pell (n + 1) : ℤ) + (pell n : ℤ) := by
      simp [pell]
    constructor <;> linarith

private lemma alpha_norm_pow (n : ℕ) :
    ((α ^ n).re) ^ 2 - 2 * ((α ^ n).im) ^ 2 = (-1 : ℤ) ^ n := by
  have h1 : (α ^ n).norm = α.norm ^ n := Zsqrtd.normMonoidHom.map_pow α n
  have h2 : α.norm = -1 := by decide
  rw [h2, Zsqrtd.norm_def] at h1
  linarith [show ((α ^ n).re) ^ 2 - 2 * ((α ^ n).im) ^ 2 =
    (α ^ n).re * (α ^ n).re - 2 * (α ^ n).im * (α ^ n).im by ring]

private lemma omega_pow_odd (m : ℕ) : ω ^ (2 * m + 1) = ⟨0, (2 : ℤ) ^ m⟩ := by
  induction m with
  | zero => simp [ω]
  | succ m ih =>
    have hpow : ω ^ (2 * (m + 1) + 1) = ω ^ (2 * m + 1) * (ω * ω) := by ring
    rw [hpow, ih]
    ext
    · simp [ω]
    · simp [ω, pow_succ]

private def reMod (p : ℕ) : ℤ√2 →+ ZMod p where
  toFun z := (z.re : ZMod p)
  map_zero' := by simp
  map_add' x y := by simp

private def imMod (p : ℕ) : ℤ√2 →+ ZMod p where
  toFun z := (z.im : ZMod p)
  map_zero' := by simp
  map_add' x y := by simp

private lemma reMod_mul_natCast (p : ℕ) (z : ℤ√2) (c : ℕ) :
    reMod p (z * (c : ℤ√2)) = reMod p z * (c : ZMod p) := by
  change ((z * (c : ℤ√2)).re : ZMod p) = (z.re : ZMod p) * (c : ZMod p)
  simp [Zsqrtd.re_mul]

private lemma imMod_mul_natCast (p : ℕ) (z : ℤ√2) (c : ℕ) :
    imMod p (z * (c : ℤ√2)) = imMod p z * (c : ZMod p) := by
  change ((z * (c : ℤ√2)).im : ZMod p) = (z.im : ZMod p) * (c : ZMod p)
  simp [Zsqrtd.im_mul]

private lemma alpha_pow_prime_mod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    modEq p (α ^ p) ⟨1, (2 : ℤ) ^ (p / 2)⟩ := by
  have hp : p.Prime := Fact.out
  have hα : α = 1 + ω := by ext <;> simp [α, ω]
  have hodd : 2 * (p / 2) + 1 = p := by
    have h2 : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
    omega
  have hωp : ω ^ p = ⟨0, (2 : ℤ) ^ (p / 2)⟩ := by
    simpa only [hodd] using omega_pow_odd (p / 2)
  have hsum : α ^ p = ∑ k ∈ Finset.range (p + 1), 1 ^ k * ω ^ (p - k) * (p.choose k : ℤ√2) := by
    rw [hα, add_pow]
  have hchoose_zero : ∀ k ∈ Finset.range p, k ≠ 0 → (p.choose k : ZMod p) = 0 := by
    intro k hk hk0
    rw [Finset.mem_range] at hk
    exact (ZMod.natCast_eq_zero_iff (p.choose k) p).mpr (hp.dvd_choose_self hk0 hk)
  have hre : reMod p (α ^ p) = 1 := by
    rw [hsum, map_sum, Finset.sum_range_succ]
    have hrest : ∑ k ∈ Finset.range p, reMod p (1 ^ k * ω ^ (p - k) * (p.choose k : ℤ√2)) =
        reMod p (ω ^ p) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        rw [reMod_mul_natCast, hchoose_zero k hk hk0, mul_zero]
      · intro h0
        exfalso
        exact h0 (Finset.mem_range.mpr hp.pos)
    rw [hrest, hωp]
    simp [reMod]
  have him : imMod p (α ^ p) = ((2 : ℤ) ^ (p / 2) : ZMod p) := by
    rw [hsum, map_sum, Finset.sum_range_succ]
    have hrest : ∑ k ∈ Finset.range p, imMod p (1 ^ k * ω ^ (p - k) * (p.choose k : ℤ√2)) =
        imMod p (ω ^ p) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        rw [imMod_mul_natCast, hchoose_zero k hk hk0, mul_zero]
      · intro h0
        exfalso
        exact h0 (Finset.mem_range.mpr hp.pos)
    rw [hrest, hωp]
    simp [imMod]
  exact ⟨by simpa [reMod] using hre, by simpa [imMod] using him⟩

private lemma alpha_scale_mod (p a : ℕ) (ha : ((α ^ a).im : ZMod p) = 0) (k r : ℕ) :
    ((α ^ (k * a + r)).re : ZMod p) = ((α ^ a).re : ZMod p) ^ k * ((α ^ r).re : ZMod p) ∧
    ((α ^ (k * a + r)).im : ZMod p) = ((α ^ a).re : ZMod p) ^ k * ((α ^ r).im : ZMod p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : α ^ ((k + 1) * a + r) = α ^ a * α ^ (k * a + r) := by
      rw [← pow_add]
      congr 1
      ring
    rw [hpow]
    constructor
    · simp only [Zsqrtd.re_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat, ha, ih.1]
      ring
    · simp only [Zsqrtd.im_mul, Int.cast_add, Int.cast_mul, ha, ih.2]
      ring

private lemma pell_dvd_iff_im_zero (p n : ℕ) :
    p ∣ pell n ↔ ((α ^ n).im : ZMod p) = 0 := by
  rw [(pell_alpha n).1, Int.cast_natCast, ZMod.natCast_eq_zero_iff]

private lemma period_cond_iff (p t : ℕ) :
    (p ∣ pell t ∧ pell (t + 1) % p = 1 % p) ↔ modEq p (α ^ t) 1 := by
  have h1 : pell (t + 1) % p = 1 % p ↔ (pell (t + 1) : ZMod p) = 1 := by
    rw [← ZMod.natCast_eq_natCast_iff' (pell (t + 1)) 1 p]
    simp
  rw [pell_dvd_iff_im_zero, h1, modEq]
  have hre : ((α ^ t).re : ZMod p) = (pell (t + 1) : ZMod p) - (pell t : ZMod p) := by
    rw [(pell_alpha t).2]
    push_cast
    rfl
  have him : ((α ^ t).im : ZMod p) = (pell t : ZMod p) := by
    rw [(pell_alpha t).1]
    push_cast
    rfl
  simp only [Zsqrtd.re_one, Zsqrtd.im_one, Int.cast_one, Int.cast_zero]
  constructor
  · rintro ⟨hz, h1'⟩
    refine ⟨?_, hz⟩
    rw [hre, ← him, hz, sub_zero, h1']
  · rintro ⟨hr, hi⟩
    refine ⟨hi, ?_⟩
    rw [hre, ← him, hi, sub_zero] at hr
    exact hr

private lemma two_ne_zero_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  intro h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
  have hge : 2 ≤ p := hp.two_le
  exact hp2 (le_antisymm hle hge)

private lemma neg_one_ne_one_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (-1 : ZMod p) ≠ (1 : ZMod p) := by
  intro h
  have h2 : (2 : ZMod p) = 0 := by
    have : (1 : ZMod p) + 1 = 0 := by linear_combination -h
    simpa [one_add_one_eq_two] using this
  exact two_ne_zero_zmod p hp2 h2

private lemma alpha_pow_sub_one_of_two_pow_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (he : (2 : ZMod p) ^ (p / 2) = 1) :
    modEq p (α ^ (p - 1)) 1 := by
  have hp : p.Prime := Fact.out
  have hαp : modEq p (α ^ p) α := by
    have h := alpha_pow_prime_mod p hp2
    refine ⟨h.1, ?_⟩
    have hc : (((2 : ℤ) ^ (p / 2) : ℤ) : ZMod p) = 1 := by simpa using he
    simpa [α, hc] using h.2
  have hinv : α * (⟨-1, 1⟩ : ℤ√2) = 1 := by decide
  have hsplit : α ^ (p - 1) = α ^ p * (⟨-1, 1⟩ : ℤ√2) := by
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
    calc
      α ^ (p - 1) = α ^ (p - 1) * 1 := (mul_one _).symm
      _ = α ^ (p - 1) * (α * ⟨-1, 1⟩) := by rw [hinv]
      _ = (α ^ (p - 1) * α) * ⟨-1, 1⟩ := by rw [mul_assoc]
      _ = α ^ p * ⟨-1, 1⟩ := by rw [← pow_succ, hp1]
  rw [hsplit]
  simpa [hinv] using modEq_mul hαp (modEq_refl p ⟨-1, 1⟩)

private lemma alpha_pow_add_one_of_two_pow_neg_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (he : (2 : ZMod p) ^ (p / 2) = -1) :
    modEq p (α ^ (p + 1)) (-1) := by
  have hαp : modEq p (α ^ p) ⟨1, -1⟩ := by
    have h := alpha_pow_prime_mod p hp2
    refine ⟨h.1, ?_⟩
    have hc : (((2 : ℤ) ^ (p / 2) : ℤ) : ZMod p) = -1 := by simpa using he
    simpa [hc] using h.2
  have hmul : (⟨1, -1⟩ : ℤ√2) * α = -1 := by decide
  rw [pow_succ]
  simpa [hmul] using modEq_mul hαp (modEq_refl p α)

private lemma periodSet_nonempty (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ({t : ℕ | 0 < t ∧ p ∣ pell t ∧ pell (t + 1) % p = 1 % p}).Nonempty := by
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp2
  have hodd : 2 * (p / 2) = p - 1 := by
    have h2 : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
    omega
  have hsq : ((2 : ZMod p) ^ (p / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, hodd]
    exact ZMod.pow_card_sub_one_eq_one h2ne
  rcases sq_eq_one_iff.mp hsq with he | he
  · refine ⟨p - 1, ?_, (period_cond_iff p (p - 1)).mpr (alpha_pow_sub_one_of_two_pow_one p hp2 he)⟩
    have := hp.two_le
    omega
  · have h1 := alpha_pow_add_one_of_two_pow_neg_one p hp2 he
    have h2 : modEq p (α ^ (2 * (p + 1))) 1 := by
      have hpow : α ^ (2 * (p + 1)) = α ^ (p + 1) * α ^ (p + 1) := by ring
      rw [hpow]
      have hm : (-1 : ℤ√2) * (-1 : ℤ√2) = 1 := by decide
      simpa [hm] using modEq_mul h1 h1
    exact ⟨2 * (p + 1), by positivity, (period_cond_iff p (2 * (p + 1))).mpr h2⟩

private lemma odd_prime_structure (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ a : ℕ, 0 < a ∧
      (∀ n : ℕ, p ∣ pell n ↔ a ∣ n) ∧
      ((α ^ a).re : ZMod p) ^ 2 = (-1 : ZMod p) ^ a ∧
      period p = orderOf ((α ^ a).re : ZMod p) * a ∧
      zeros p = orderOf ((α ^ a).re : ZMod p) ∧
      (∀ t : ℕ, 0 < t → p ∣ pell t → pell (t + 1) % p = 1 % p → period p ∣ t) := by
  let Pset : Set ℕ := {t : ℕ | 0 < t ∧ p ∣ pell t ∧ pell (t + 1) % p = 1 % p}
  have hPne : Pset.Nonempty := periodSet_nonempty p hp2
  have hPmem : period p ∈ Pset := Nat.sInf_mem hPne
  let Zset : Set ℕ := {k : ℕ | 0 < k ∧ p ∣ pell k}
  have hZne : Zset.Nonempty := ⟨period p, hPmem.1, hPmem.2.1⟩
  let a : ℕ := sInf Zset
  have ha_mem : a ∈ Zset := Nat.sInf_mem hZne
  have ha_pos : 0 < a := ha_mem.1
  have ha_dvd : p ∣ pell a := ha_mem.2
  have ha_min : ∀ k : ℕ, 0 < k → p ∣ pell k → a ≤ k :=
    fun k hk1 hk2 => Nat.sInf_le ⟨hk1, hk2⟩
  have ha_im : ((α ^ a).im : ZMod p) = 0 := (pell_dvd_iff_im_zero p a).mp ha_dvd
  set c : ZMod p := ((α ^ a).re : ZMod p)
  have hc2 : c ^ 2 = (-1 : ZMod p) ^ a := by
    have hnorm := congrArg (Int.cast (R := ZMod p)) (alpha_norm_pow a)
    push_cast at hnorm
    rw [ha_im] at hnorm
    linear_combination hnorm
  have hc4 : c ^ 4 = 1 := by
    calc
      c ^ 4 = (c ^ 2) ^ 2 := by ring
      _ = ((-1 : ZMod p) ^ a) ^ 2 := by rw [hc2]
      _ = ((-1 : ZMod p) ^ 2) ^ a := by rw [← pow_mul, mul_comm, pow_mul]
      _ = 1 := by simp
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0] at hc4
    norm_num at hc4
  have hfin : IsOfFinOrder c := isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by norm_num, hc4⟩
  set d : ℕ := orderOf c
  have hd_pos : 0 < d := hfin.orderOf_pos
  have hd_pow : c ^ d = 1 := pow_orderOf_eq_one c
  have hdvd_iff : ∀ n : ℕ, p ∣ pell n ↔ a ∣ n := by
    intro n
    rw [pell_dvd_iff_im_zero]
    have hdiv : n = (n / a) * a + n % a := by
      rw [mul_comm]
      exact (Nat.div_add_mod n a).symm
    have hsc := (alpha_scale_mod p a ha_im (n / a) (n % a)).2
    rw [← hdiv] at hsc
    rw [hsc, mul_eq_zero]
    have hcp : ((α ^ a).re : ZMod p) ^ (n / a) ≠ 0 := pow_ne_zero _ hc_ne
    simp only [hcp, false_or, ← pell_dvd_iff_im_zero]
    constructor
    · intro hmod
      by_contra hnd
      have hpos : 0 < n % a := Nat.pos_of_ne_zero (fun hz => hnd (Nat.dvd_of_mod_eq_zero hz))
      have hlt : n % a < a := Nat.mod_lt n ha_pos
      have hle := ha_min (n % a) hpos hmod
      omega
    · intro hdvd
      rw [Nat.mod_eq_zero_of_dvd hdvd]
      simp [pell]
  have hPset_char : ∀ t : ℕ, t ∈ Pset ↔ ∃ k : ℕ, 0 < k ∧ t = k * a ∧ c ^ k = 1 := by
    intro t
    constructor
    · intro ht
      have hta : a ∣ t := (hdvd_iff t).mp ht.2.1
      rcases hta with ⟨k, rfl⟩
      have hkpos : 0 < k := by
        rcases eq_or_ne k 0 with rfl | hk0
        · have hpos : 0 < a * 0 := ht.1
          omega
        · omega
      have hmod := (period_cond_iff p (a * k)).mp ht.2
      have hsc := (alpha_scale_mod p a ha_im k 0).1
      rw [add_zero] at hsc
      have hre0 : ((α ^ 0).re : ZMod p) = 1 := by simp
      rw [hre0, mul_one] at hsc
      have hck : c ^ k = 1 := by
        have hm1 : ((α ^ (k * a)).re : ZMod p) = 1 := by
          simpa [mul_comm] using hmod.1
        rw [← hsc, hm1]
      exact ⟨k, hkpos, mul_comm a k, hck⟩
    · rintro ⟨k, hkpos, rfl, hck⟩
      refine ⟨Nat.mul_pos hkpos ha_pos, ?_⟩
      apply (period_cond_iff p (k * a)).mpr
      have hsc := alpha_scale_mod p a ha_im k 0
      rw [add_zero] at hsc
      have hre0 : ((α ^ 0).re : ZMod p) = 1 := by simp
      have him0 : ((α ^ 0).im : ZMod p) = 0 := by simp
      dsimp only [c] at hck
      constructor
      · simpa [hre0, hck] using hsc.1
      · simpa [him0] using hsc.2
  have hper_eq : period p = d * a := by
    apply le_antisymm
    · exact Nat.sInf_le ((hPset_char (d * a)).mpr ⟨d, hd_pos, rfl, hd_pow⟩)
    · rcases (hPset_char (period p)).mp hPmem with ⟨k, hkpos, hkeq, hck⟩
      have hdk : d ∣ k := orderOf_dvd_of_pow_eq_one hck
      have hdle : d ≤ k := Nat.le_of_dvd hkpos hdk
      rw [hkeq]
      exact Nat.mul_le_mul_right a hdle
  have hper_dvd : ∀ t : ℕ, 0 < t → p ∣ pell t → pell (t + 1) % p = 1 % p → period p ∣ t := by
    intro t ht1 ht2 ht3
    rcases (hPset_char t).mp ⟨ht1, ht2, ht3⟩ with ⟨k, _, rfl, hck⟩
    rw [hper_eq]
    exact Nat.mul_dvd_mul_right (orderOf_dvd_of_pow_eq_one hck) a
  have hzeros_eq : zeros p = d := by
    unfold zeros
    rw [hper_eq]
    have hfilt : (Finset.range (d * a)).filter (fun i => p ∣ pell i) =
        (Finset.range d).image (fun j => j * a) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hdvd_iff]
      constructor
      · rintro ⟨hlt, hi⟩
        rcases hi with ⟨j, rfl⟩
        refine ⟨j, ?_, mul_comm j a⟩
        exact Nat.lt_of_mul_lt_mul_right (by simpa [mul_comm] using hlt)
      · rintro ⟨j, hj, rfl⟩
        exact ⟨Nat.mul_lt_mul_of_pos_right hj ha_pos, dvd_mul_left a j⟩
    rw [hfilt, Finset.card_image_of_injective _ (fun x y hxy => Nat.eq_of_mul_eq_mul_right ha_pos hxy),
      Finset.card_range]
  exact ⟨a, ha_pos, hdvd_iff, hc2, hper_eq, hzeros_eq, hper_dvd⟩

private lemma zeros_two_eq_one : zeros 2 = 1 := by
  have hper : period 2 = 2 := by
    unfold period
    apply le_antisymm
    · apply Nat.sInf_le
      decide
    · apply le_csInf
      · exact ⟨2, by decide⟩
      · intro t ht
        rcases ht with ⟨htpos, htdvd, _⟩
        by_contra hlt
        have ht1 : t = 1 := by omega
        subst ht1
        simp [pell] at htdvd
  unfold zeros
  rw [hper]
  decide

private lemma case_mod8_five (p : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5) : zeros p ≠ 2 := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨a, _, hdvd_iff, hc2, _, hzeros_eq, _⟩ := odd_prime_structure p hp2
  intro hz
  rw [hzeros_eq] at hz
  have hc_sq : ((α ^ a).re : ZMod p) ^ 2 = 1 := by
    have hpow := pow_orderOf_eq_one ((α ^ a).re : ZMod p)
    simpa [hz] using hpow
  have ha_even : 2 ∣ a := by
    by_contra hodd
    have ha_mod : a % 2 = 1 := by omega
    have hneg : (-1 : ZMod p) ^ a = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr ha_mod)
    rw [hneg] at hc2
    exact neg_one_ne_one_zmod p hp2 (hc2.symm.trans hc_sq)
  have hnsq2 : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]
    omega
  have hleg : legendreSym p 2 = -1 := (legendreSym.eq_neg_one_iff p).mpr (by simpa using hnsq2)
  have he : (2 : ZMod p) ^ (p / 2) = -1 := by
    have hpow := legendreSym.eq_pow p 2
    rw [hleg] at hpow
    simpa using hpow.symm
  have hαp1 : modEq p (α ^ (p + 1)) (-1) := alpha_pow_add_one_of_two_pow_neg_one p hp2 he
  set m : ℕ := (p + 1) / 2
  have h2m : 2 * m = p + 1 := by omega
  have hmodd : m % 2 = 1 := by omega
  have hsq : α ^ (p + 1) = α ^ m * α ^ m := by
    rw [← pow_add, ← two_mul, h2m]
  set x : ZMod p := ((α ^ m).re : ZMod p)
  set y : ZMod p := ((α ^ m).im : ZMod p)
  have hre_eq : x ^ 2 + 2 * y ^ 2 = -1 := by
    have h1 := hαp1.1
    rw [hsq] at h1
    simp only [Zsqrtd.re_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      Zsqrtd.re_neg, Zsqrtd.re_one, Int.cast_neg, Int.cast_one] at h1
    linear_combination h1
  have him_eq : 2 * x * y = 0 := by
    have h2 := hαp1.2
    rw [hsq] at h2
    simp only [Zsqrtd.im_mul, Int.cast_add, Int.cast_mul,
      Zsqrtd.im_neg, Zsqrtd.im_one, Int.cast_neg, Int.cast_zero] at h2
    linear_combination h2
  have hy0 : y = 0 := by
    by_contra hyne
    have h2x : 2 * x = 0 := (mul_eq_zero.mp him_eq).resolve_right hyne
    have hx0 : x = 0 := (mul_eq_zero.mp h2x).resolve_left (two_ne_zero_zmod p hp2)
    rw [hx0] at hre_eq
    have h2y2 : 2 * y ^ 2 = -1 := by linear_combination hre_eq
    have hsq_neg2 : IsSquare (-2 : ZMod p) := by
      refine ⟨y⁻¹, ?_⟩
      have hyinv : y * y⁻¹ = 1 := mul_inv_cancel₀ hyne
      calc
        (-2 : ZMod p) = (-2 : ZMod p) * (y * y⁻¹) ^ 2 := by rw [hyinv, one_pow, mul_one]
        _ = -(2 * y ^ 2) * (y⁻¹ * y⁻¹) := by ring
        _ = -(-1) * (y⁻¹ * y⁻¹) := by rw [h2y2]
        _ = y⁻¹ * y⁻¹ := by ring
    have hmod8 := (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq_neg2
    omega
  have hm_dvd : p ∣ pell m := (pell_dvd_iff_im_zero p m).mpr hy0
  have ham : a ∣ m := (hdvd_iff m).mp hm_dvd
  have h2m_dvd : 2 ∣ m := dvd_trans ha_even ham
  omega

private lemma case_mod8_seven (p : ℕ) [Fact p.Prime] (hp7 : p % 8 = 7) : zeros p ≠ 2 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  obtain ⟨a, _, _, hc2, hper_eq, hzeros_eq, hper_dvd⟩ := odd_prime_structure p hp2
  intro hz
  rw [hzeros_eq] at hz
  have hc_sq : ((α ^ a).re : ZMod p) ^ 2 = 1 := by
    have hpow := pow_orderOf_eq_one ((α ^ a).re : ZMod p)
    simpa [hz] using hpow
  have ha_even : 2 ∣ a := by
    by_contra hodd
    have ha_mod : a % 2 = 1 := by omega
    have hneg : (-1 : ZMod p) ^ a = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr ha_mod)
    rw [hneg] at hc2
    exact neg_one_ne_one_zmod p hp2 (hc2.symm.trans hc_sq)
  have hsq2 : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr hp7)
  rcases hsq2 with ⟨s, hs⟩
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [hs0, mul_zero] at hs
    exact two_ne_zero_zmod p hp2 hs
  have hodd : 2 * (p / 2) = p - 1 := by omega
  have he : (2 : ZMod p) ^ (p / 2) = 1 := by
    rw [hs, ← sq, ← pow_mul, hodd]
    exact ZMod.pow_card_sub_one_eq_one hs_ne
  have hmod1 := alpha_pow_sub_one_of_two_pow_one p hp2 he
  have hcond := (period_cond_iff p (p - 1)).mpr hmod1
  have hdvd_pm1 : period p ∣ p - 1 := hper_dvd (p - 1) (by omega) hcond.1 hcond.2
  have h4_per : 4 ∣ period p := by
    rw [hper_eq, hz]
    rcases ha_even with ⟨k, rfl⟩
    exact ⟨k, by ring⟩
  have h4_pm1 : 4 ∣ p - 1 := dvd_trans h4_per hdvd_pm1
  omega

end OMA.P_oeis_a309581_R1_H2

theorem OMA.solution : OMA.R_oeis_a309581_R1.H2 := by
  intro p hp hz
  by_cases hp2 : p = 2
  · subst hp2
    exact False.elim (by rw [OMA.P_oeis_a309581_R1_H2.zeros_two_eq_one] at hz; omega)
  · have : Fact p.Prime := ⟨hp⟩
    have hodd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
    have hcases : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases hcases with h1 | h3 | h5 | h7
    · exact Or.inl h1
    · exact Or.inr h3
    · exact False.elim (OMA.P_oeis_a309581_R1_H2.case_mod8_five p h5 hz)
    · exact False.elim (OMA.P_oeis_a309581_R1_H2.case_mod8_seven p h7 hz)
