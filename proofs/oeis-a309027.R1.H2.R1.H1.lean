import OMAReductions.R_oeis_a309027_R1_H2_R1

/-!
Proof of `oeis-a309027.R1.H2.R1.H1`: every integer solution to `Y^2 = X^3 - 72` has `Y` even.
If `Y` were odd, then `X` would be odd and `X^2 + 2*X + 4 = (X + 1)^2 + 3 ≡ 3 (mod 4)` would
have a prime factor `p ≡ 3 (mod 4)` dividing `(X - 2) * (X^2 + 2*X + 4) = X^3 - 8 = Y^2 + 8^2`,
making `-1` a square modulo `p`, a contradiction.
-/

-- Step oeis-a309027.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a309027.R1.H2.R1
-- Credit: @dicksonsam
-- H1 := ∀ X Y : ℤ, Y^2 = X^3 - 72 → Even Y

private lemma exists_prime_dvd_mod_four_eq_three (m : ℕ) (hm : m % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm1 : m ≠ 1 := by omega
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm1
    have hpm : p ∣ m := Nat.minFac_dvd m
    obtain ⟨k, hk⟩ := hpm
    have hmod : (p * k) % 4 = 3 := by rwa [← hk]
    have hp_odd : p % 2 = 1 := by
      by_contra h
      have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      have h2m : (p * k) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2 k)
      omega
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hp1 | hp3
    · have hk3 : k % 4 = 3 := by
        have hmul : (p * k) % 4 = ((p % 4) * (k % 4)) % 4 := Nat.mul_mod p k 4
        rw [hp1, one_mul, Nat.mod_mod] at hmul
        omega
      have hkl : k < m := by
        have hp2 : 2 ≤ p := hp.two_le
        have hkpos : 0 < k := by
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · simp at hk
            omega
          · exact hkpos
        nlinarith
      obtain ⟨q, hq, hq3, hqk⟩ := ih k hkl hk3
      exact ⟨q, hq, hq3, hqk.trans ⟨p, by rw [hk, mul_comm]⟩⟩
    · exact ⟨p, hp, hp3, ⟨k, hk⟩⟩

private lemma not_dvd_sq_add_sixty_four {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (Y : ℤ)
    (hdvd : (p : ℤ) ∣ Y ^ 2 + 64) : False := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hz : ((Y ^ 2 + 64 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (Y ^ 2 + 64) p).mpr hdvd
  push_cast at hz
  have h8ne : (8 : ZMod p) ≠ 0 := by
    intro h8
    have h8dvd : p ∣ 8 := (ZMod.natCast_eq_zero_iff 8 p).mp (by simpa using h8)
    have h2dvd : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 by norm_num; exact h8dvd)
    have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp h2dvd).resolve_left hp.ne_one
    omega
  have hsq : ((Y : ZMod p) * (8 : ZMod p)⁻¹) ^ 2 = -1 := by
    have hY2 : (Y : ZMod p) ^ 2 = -((8 : ZMod p) ^ 2) := by
      linear_combination hz
    rw [mul_pow, hY2, neg_mul, ← mul_pow, mul_inv_cancel₀ h8ne, one_pow]
  have hne3 : p % 4 ≠ 3 :=
    (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp
      ⟨(Y : ZMod p) * (8 : ZMod p)⁻¹, by simpa [sq] using hsq.symm⟩
  exact hne3 hp3

theorem OMA.solution : OMA.R_oeis_a309027_R1_H2_R1.H1 := by
  intro X Y hXY
  by_contra hnot
  have hYodd : Y % 2 = 1 := by
    rcases Int.even_or_odd Y with he | ⟨k, rfl⟩
    · exact absurd he hnot
    · omega
  have hXodd : X % 2 = 1 := by
    by_contra hX
    have hXe : ∃ k : ℤ, X = 2 * k := ⟨X / 2, by omega⟩
    obtain ⟨k, rfl⟩ := hXe
    have hY2 : Y ^ 2 % 2 = 1 := by
      obtain ⟨j, hj⟩ : ∃ j : ℤ, Y = 2 * j + 1 := ⟨Y / 2, by omega⟩
      rw [hj]
      have : (2 * j + 1) ^ 2 = 2 * (2 * j ^ 2 + 2 * j) + 1 := by ring
      omega
    have hX3 : ((2 * k) ^ 3 - 72) % 2 = 0 := by
      have : (2 * k) ^ 3 - 72 = 2 * (4 * k ^ 3 - 36) := by ring
      omega
    omega
  have hX1 : ∃ t : ℤ, X + 1 = 2 * t := ⟨(X + 1) / 2, by omega⟩
  obtain ⟨t, ht⟩ := hX1
  have hquad : X ^ 2 + 2 * X + 4 = 4 * t ^ 2 + 3 := by
    have : X ^ 2 + 2 * X + 4 = (X + 1) ^ 2 + 3 := by ring
    rw [this, ht]
    ring
  have hm_pos : 0 ≤ X ^ 2 + 2 * X + 4 := by
    rw [hquad]
    nlinarith [sq_nonneg t]
  let m : ℕ := (X ^ 2 + 2 * X + 4).toNat
  have hm_eq : (m : ℤ) = X ^ 2 + 2 * X + 4 := Int.toNat_of_nonneg hm_pos
  have hm4 : m % 4 = 3 := by
    have h4 : (m : ℤ) % 4 = 3 := by
      rw [hm_eq, hquad]
      omega
    omega
  obtain ⟨p, hp, hp3, hpm⟩ := exists_prime_dvd_mod_four_eq_three m hm4
  have hpZ : (p : ℤ) ∣ X ^ 2 + 2 * X + 4 := by
    rw [← hm_eq]
    exact_mod_cast hpm
  have hfac : Y ^ 2 + 64 = (X - 2) * (X ^ 2 + 2 * X + 4) := by
    linear_combination hXY
  have hpdvd : (p : ℤ) ∣ Y ^ 2 + 64 := by
    rw [hfac]
    exact dvd_mul_of_dvd_right hpZ (X - 2)
  exact not_dvd_sq_add_sixty_four hp hp3 Y hpdvd
