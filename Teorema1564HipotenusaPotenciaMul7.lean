import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Teorema #1564 del Índice Maestro de MILO (`cierre_hipotenusa_potencia_primo_e_impar_y_mul7_sector_mixto_c2_8_163`)

Extracto formal puro y autocontenido de `FORMAL_N3/HipotenusaNoCuadrada_Acoplamiento_8_163.lean`
(Sección 8.163, líneas 616–761) en Lean 4.36.0 + Mathlib (`0` sorry, sin `native_decide`,
únicamente axiomas estándar).
-/

namespace CuadradosMagicos3x3.Nivel3.Seccion8_163

private lemma nat_gcd_sq (x K : ℕ) : (Nat.gcd x K) ^ 2 = Nat.gcd (x ^ 2) (K ^ 2) := by
  by_cases hg0 : Nat.gcd x K = 0
  · have hx0 : x = 0 := (Nat.gcd_eq_zero_iff.mp hg0).1
    have hK0 : K = 0 := (Nat.gcd_eq_zero_iff.mp hg0).2
    subst hx0; subst hK0; rfl
  · have hg_pos : 0 < Nat.gcd x K := Nat.pos_of_ne_zero hg0
    obtain ⟨x', hx'⟩ := Nat.gcd_dvd_left x K
    obtain ⟨K', hK'⟩ := Nat.gcd_dvd_right x K
    have hcop' : Nat.Coprime x' K' := by
      have h1 : Nat.gcd x K * Nat.gcd x' K' = Nat.gcd x K := by
        rw [← Nat.gcd_mul_left, ← hx', ← hK']
      exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using h1)
    have hcop2 : Nat.Coprime (x' ^ 2) (K' ^ 2) := (hcop'.pow_left 2).pow_right 2
    have hx2 : x ^ 2 = (Nat.gcd x K) ^ 2 * x' ^ 2 := by conv_lhs => rw [hx']; ring
    have hK2 : K ^ 2 = (Nat.gcd x K) ^ 2 * K' ^ 2 := by conv_lhs => rw [hK']; ring
    rw [hx2, hK2, Nat.gcd_mul_left, hcop2.gcd_eq_one, mul_one]

private lemma nat_sq_right_of_coprime_mul_eq_sq {a b K : ℕ}
    (hcop : Nat.Coprime a b) (hmul : a * b = K ^ 2) :
    (Nat.gcd b K) ^ 2 = b := by
  rw [nat_gcd_sq, ← hmul, mul_comm a b, sq, Nat.gcd_mul_left, hcop.symm.gcd_eq_one, mul_one]

private lemma no_sq_strictly_between {a z : ℕ} (h1 : a ^ 2 < z ^ 2) (h2 : z ^ 2 < (a + 1) ^ 2) : False := by
  have hlt1 : a < z := by
    by_contra hle
    have : z ≤ a := Nat.le_of_not_gt hle
    have := Nat.pow_le_pow_left this 2
    omega
  have hlt2 : z < a + 1 := by
    by_contra hle
    have : a + 1 ≤ z := Nat.le_of_not_gt hle
    have := Nat.pow_le_pow_left this 2
    omega
  omega

private lemma pow_odd_gt_mul_succ (x t : ℕ) (hx : 3 ≤ x) (ht : 3 ≤ t) :
    (x + 1) * t < x ^ t + 1 := by
  induction t, ht using Nat.le_induction with
  | base =>
    have hx2 : 9 ≤ x ^ 2 := by have := Nat.pow_le_pow_left hx 2; norm_num at this; exact this
    have hx3 : 9 * x ≤ x ^ 3 := by
      have := Nat.mul_le_mul_right x hx2
      have h1 : x ^ 2 * x = x ^ 3 := by ring
      omega
    omega
  | succ k hk ih =>
    have hmul : 3 * x ^ k ≤ x ^ (k + 1) := by
      have := Nat.mul_le_mul_right (x ^ k) hx
      have h1 : x * x ^ k = x ^ (k + 1) := by ring
      omega
    have hstep : (x + 1) * (k + 1) = (x + 1) * k + (x + 1) := by ring
    have h3k : (x + 1) * k + (x + 1) ≤ 3 * ((x + 1) * k) := by
      have hk1 : 1 ≤ k := by omega
      have := Nat.mul_le_mul_left (x + 1) hk1
      omega
    omega

private lemma exists_new_prime_in_step (x t B : ℕ) (hx : 3 ≤ x) (ht : t.Prime) (ht_odd : t % 2 = 1)
    (hB_eq : (x + 1) * B = x ^ t + 1) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ B ∧ ¬ (ℓ ∣ (x + 1)) := by
  have ht3 : 3 ≤ t := by have := ht.two_le; omega
  set Y : ℤ := (x : ℤ) + 1
  have hY_ne0 : Y ≠ 0 := by dsimp only [Y]; omega
  have hbin : (x : ℤ) ^ t + 1 =
      ∑ k ∈ Finset.range (t + 1), Y ^ k * (-1 : ℤ) ^ (t - k) * (t.choose k : ℤ) + 1 := by
    have hxY : (x : ℤ) = Y + (-1 : ℤ) := by dsimp only [Y]; ring
    rw [hxY, add_pow]
  have hneg1_t : (-1 : ℤ) ^ t = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr ht_odd)
  have hneg1_tm1 : (-1 : ℤ) ^ (t - 1) = 1 := by
    have hev : Even (t - 1) := by rw [Nat.even_iff]; omega
    exact hev.neg_one_pow
  have hsplit : (x : ℤ) ^ t + 1 =
      Y * (t : ℤ) + Y ^ 2 * (∑ k ∈ Finset.Ico 2 (t + 1),
        Y ^ (k - 2) * (-1 : ℤ) ^ (t - k) * (t.choose k : ℤ)) := by
    rw [hbin]
    have h0 : Finset.range (t + 1) = insert 0 (insert 1 (Finset.Ico 2 (t + 1))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h0, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_one, Nat.choose_one_right, hneg1_t, hneg1_tm1]
    rw [Finset.mul_sum]
    have hsum_eq : ∑ k ∈ Finset.Ico 2 (t + 1), Y ^ k * (-1 : ℤ) ^ (t - k) * ↑(t.choose k) =
        ∑ k ∈ Finset.Ico 2 (t + 1), Y ^ 2 * (Y ^ (k - 2) * (-1 : ℤ) ^ (t - k) * ↑(t.choose k)) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      have hpow : Y ^ k = Y ^ 2 * Y ^ (k - 2) := by rw [← pow_add]; congr 1; omega
      rw [hpow]; ring
    rw [hsum_eq]; ring
  have hB_form : (B : ℤ) - (t : ℤ) =
      Y * (∑ k ∈ Finset.Ico 2 (t + 1), Y ^ (k - 2) * (-1 : ℤ) ^ (t - k) * (t.choose k : ℤ)) := by
    have hYB : Y * (B : ℤ) = (x : ℤ) ^ t + 1 := by dsimp only [Y]; exact_mod_cast hB_eq
    rw [hsplit] at hYB
    have : Y * ((B : ℤ) - (t : ℤ) - Y * ∑ k ∈ Finset.Ico 2 (t + 1),
        Y ^ (k - 2) * (-1 : ℤ) ^ (t - k) * (t.choose k : ℤ)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hY_ne0
    · linarith
  have hY_dvd : Y ∣ ((B : ℤ) - (t : ℤ)) := ⟨_, hB_form⟩
  have hgcd_dvd : Nat.gcd B (x + 1) ∣ t := by
    have hgB : ((Nat.gcd B (x + 1) : ℕ) : ℤ) ∣ (B : ℤ) := by exact_mod_cast Nat.gcd_dvd_left B (x + 1)
    have hgY : ((Nat.gcd B (x + 1) : ℕ) : ℤ) ∣ Y := by dsimp only [Y]; exact_mod_cast Nat.gcd_dvd_right B (x + 1)
    have hgBt : ((Nat.gcd B (x + 1) : ℕ) : ℤ) ∣ ((B : ℤ) - (t : ℤ)) := dvd_trans hgY hY_dvd
    have hgt : ((Nat.gcd B (x + 1) : ℕ) : ℤ) ∣ (t : ℤ) := by
      have : (t : ℤ) = (B : ℤ) - ((B : ℤ) - (t : ℤ)) := by ring
      rw [this]; exact dvd_sub hgB hgBt
    exact Int.ofNat_dvd.mp hgt
  have ht2_dvd : t ∣ (x + 1) → ((t : ℤ) ^ 2) ∣ ((B : ℤ) - (t : ℤ)) := by
    intro htY_nat
    have htY : (t : ℤ) ∣ Y := by dsimp only [Y]; exact_mod_cast htY_nat
    rw [hB_form]
    have hsum_dvd : (t : ℤ) ∣ ∑ k ∈ Finset.Ico 2 (t + 1),
        Y ^ (k - 2) * (-1 : ℤ) ^ (t - k) * (t.choose k : ℤ) := by
      apply Finset.dvd_sum
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      by_cases hk_eq2 : k = 2
      · subst hk_eq2
        have ht_ch2 : t ∣ t.choose 2 := by
          rw [Nat.choose_two_right]
          have h2tm1 : 2 ∣ (t - 1) := by omega
          rcases h2tm1 with ⟨m, hm⟩
          rw [hm]
          have : t * (2 * m) / 2 = t * m := by
            have h1 : t * (2 * m) = 2 * (t * m) := by ring
            rw [h1, Nat.mul_div_right _ (by decide)]
          rw [this]; exact dvd_mul_right t m
        have ht_ch2z : (t : ℤ) ∣ (t.choose 2 : ℤ) := by exact_mod_cast ht_ch2
        exact dvd_mul_of_dvd_right ht_ch2z _
      · have ht_pow : (t : ℤ) ∣ Y ^ (k - 2) := dvd_pow htY (by omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht_pow _) _
    have hprod := mul_dvd_mul htY hsum_dvd
    simpa [sq] using hprod
  have ht_lt_B : t < B := by
    have hlt := pow_odd_gt_mul_succ x t hx ht3
    rw [← hB_eq] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  by_cases htY : t ∣ (x + 1)
  · have ht2B : ((t : ℤ) ^ 2) ∣ ((B : ℤ) - (t : ℤ)) := ht2_dvd htY
    have htB : t ∣ B := by
      have : (t : ℤ) ∣ ((B : ℤ) - (t : ℤ)) := dvd_trans (dvd_pow_self _ (by decide)) ht2B
      have : (t : ℤ) ∣ (B : ℤ) := by
        have h1 : (B : ℤ) = ((B : ℤ) - (t : ℤ)) + (t : ℤ) := by ring
        rw [h1]; exact dvd_add this (dvd_refl _)
      exact Int.ofNat_dvd.mp this
    rcases htB with ⟨m, hm⟩
    have hm_gt1 : 1 < m := by nlinarith
    obtain ⟨ℓ, hℓp, hℓm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hℓ_ne_t : ℓ ≠ t := by
      intro hEq; rw [hEq] at hℓm
      have ht2_B : t ^ 2 ∣ B := by rcases hℓm with ⟨r, hr⟩; exact ⟨r, by rw [hm, hr]; ring⟩
      have ht2_t : ((t : ℤ) ^ 2) ∣ (t : ℤ) := by
        have hsub : ((t : ℤ) ^ 2) ∣ ((B : ℤ) - ((B : ℤ) - (t : ℤ))) :=
          dvd_sub (by exact_mod_cast ht2_B) ht2B
        have h1 : (B : ℤ) - ((B : ℤ) - (t : ℤ)) = (t : ℤ) := by ring
        rwa [h1] at hsub
      have ht2_tN : t ^ 2 ∣ t := Int.ofNat_dvd.mp ht2_t
      have hle := Nat.le_of_dvd (by omega) ht2_tN
      have : t * t ≤ t := by simpa [sq] using hle
      nlinarith
    refine ⟨ℓ, hℓp, dvd_trans hℓm ⟨t, by rw [hm, mul_comm]⟩, ?_⟩
    intro hℓY
    have hℓg : ℓ ∣ Nat.gcd B (x + 1) := Nat.dvd_gcd (dvd_trans hℓm ⟨t, by rw [hm, mul_comm]⟩) hℓY
    have hℓt : ℓ ∣ t := dvd_trans hℓg hgcd_dvd
    exact hℓ_ne_t ((Nat.prime_dvd_prime_iff_eq hℓp ht).mp hℓt)
  · obtain ⟨ℓ, hℓp, hℓB⟩ := Nat.exists_prime_and_dvd (by omega : B ≠ 1)
    refine ⟨ℓ, hℓp, hℓB, ?_⟩
    intro hℓY
    have hℓg : ℓ ∣ Nat.gcd B (x + 1) := Nat.dvd_gcd hℓB hℓY
    have hℓt : ℓ ∣ t := dvd_trans hℓg hgcd_dvd
    have hEq := (Nat.prime_dvd_prime_iff_eq hℓp ht).mp hℓt
    subst hEq
    exact htY hℓY

private lemma odd_add_one_dvd_pow_add_one (x : ℕ) :
    ∀ k : ℕ, (x + 1) ∣ (x ^ (2 * k + 1) + 1) := by
  intro k
  apply Int.ofNat_dvd.mp
  push_cast
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨m, hm⟩
    refine ⟨(x : ℤ) ^ 2 * m - ((x : ℤ) - 1), ?_⟩
    calc (x : ℤ) ^ (2 * (k + 1) + 1) + 1
        = (x : ℤ) ^ 2 * ((x : ℤ) ^ (2 * k + 1) + 1) - ((x : ℤ) ^ 2 - 1) := by ring
      _ = (x : ℤ) ^ 2 * (((x : ℤ) + 1) * m) - ((x : ℤ) ^ 2 - 1) := by rw [hm]
      _ = ((x : ℤ) + 1) * ((x : ℤ) ^ 2 * m - ((x : ℤ) - 1)) := by ring

/-- **Teorema #1564 (Sección 8.163) — Cierre incondicional de hipotenusa potencia de un solo primo
    `H = p^k` cuando `e` tiene un factor primo impar (`2 H = q^(2 j t) + 1` posee al menos dos primos distintos)
    y cierre incondicional de `7 ∣ e` (`2 y² = x¹⁴ + 1`) para todo impar `x ≥ 3` sin restricción modular:** -/
theorem cierre_hipotenusa_potencia_primo_e_impar_y_mul7_sector_mixto_c2_8_163 :
    (∀ (q j t H : ℕ), 3 ≤ q → q % 2 = 1 → 1 ≤ j → t.Prime → t % 2 = 1 →
      2 * H = q ^ (2 * j * t) + 1 →
      (∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ p1 ≠ p2 ∧ p1 ∣ H ∧ p2 ∣ H) ∧
      (∀ (p k : ℕ), p.Prime → H ≠ p ^ k)) ∧
    (∀ (x y : ℕ), 3 ≤ x → x % 2 = 1 → 2 * y ^ 2 = x ^ 14 + 1 → False) := by
  constructor
  · intro q j t H hq hq_odd hj ht ht_odd h2H
    set x := q ^ (2 * j)
    have hx_ge9 : 9 ≤ x := by
      have hq2 : 9 ≤ q ^ 2 := by have := Nat.pow_le_pow_left hq 2; norm_num at this; exact this
      have h2j : 2 ≤ 2 * j := by omega
      have hpow : q ^ 2 ≤ q ^ (2 * j) := Nat.pow_le_pow_right (by omega) h2j
      omega
    have hx_odd : x % 2 = 1 := by
      have : (q ^ (2 * j)) % 2 = (q % 2) ^ (2 * j) % 2 := Nat.pow_mod q (2 * j) 2
      rw [hq_odd, one_pow] at this; exact this
    have h2Hj_even : 2 ∣ (x + 1) := Nat.dvd_of_mod_eq_zero (by omega)
    rcases h2Hj_even with ⟨Hj, hHj⟩
    have hHj_ge5 : 5 ≤ Hj := by omega
    have hxt_dvd : (x + 1) ∣ (x ^ t + 1) := by
      have ht_eq : t = 2 * (t / 2) + 1 := by omega
      rw [ht_eq]
      exact odd_add_one_dvd_pow_add_one x (t / 2)
    rcases hxt_dvd with ⟨B, hB_eq⟩
    have hH_prod : H = Hj * B := by
      have hpow : q ^ (2 * j * t) = x ^ t := by dsimp only [x]; rw [pow_mul]
      have h1 : 2 * H = 2 * (Hj * B) := by
        calc 2 * H = x ^ t + 1 := by rw [h2H, hpow]
          _ = (x + 1) * B := hB_eq
          _ = 2 * Hj * B := by rw [hHj]
          _ = 2 * (Hj * B) := by ring
      omega
    obtain ⟨p1, hp1, hp1_Hj⟩ := Nat.exists_prime_and_dvd (by omega : Hj ≠ 1)
    obtain ⟨p2, hp2, hp2_B, hp2_not⟩ := exists_new_prime_in_step x t B (by omega) ht ht_odd hB_eq.symm
    have hp1_ne_p2 : p1 ≠ p2 := by
      intro hEq; subst hEq
      exact hp2_not (by rw [hHj]; exact dvd_mul_of_dvd_right hp1_Hj 2)
    have hp1_H : p1 ∣ H := by rw [hH_prod]; exact dvd_mul_of_dvd_left hp1_Hj B
    have hp2_H : p2 ∣ H := by rw [hH_prod]; exact dvd_mul_of_dvd_right hp2_B Hj
    refine ⟨⟨p1, p2, hp1, hp2, hp1_ne_p2, hp1_H, hp2_H⟩, ?_⟩
    intro p k hp hHpk
    rw [hHpk] at hp1_H hp2_H
    have h1 : p1 = p := (Nat.prime_dvd_prime_iff_eq hp1 hp).mp (hp1.dvd_of_dvd_pow hp1_H)
    have h2 : p2 = p := (Nat.prime_dvd_prime_iff_eq hp2 hp).mp (hp2.dvd_of_dvd_pow hp2_H)
    exact hp1_ne_p2 (by rw [h1, h2])
  · intro x y hx hodd heq
    have hx2_ge9 : 9 ≤ x ^ 2 := by
      have := Nat.pow_le_pow_left hx 2; norm_num at this; exact this
    have hx2_even : 2 ∣ (x ^ 2 + 1) := by
      have hx2 : (x ^ 2) % 2 = 1 := by rw [sq, Nat.mul_mod, hodd]
      exact Nat.dvd_of_mod_eq_zero (by omega)
    rcases hx2_even with ⟨A, hA⟩
    set B := (x ^ 12 - x ^ 10) + (x ^ 8 - x ^ 6) + (x ^ 4 - x ^ 2) + 1
    have hle_step : ∀ k : ℕ, x ^ k ≤ x ^ (k + 2) := by
      intro k
      have h1 : 1 ≤ x ^ 2 := by omega
      have := Nat.mul_le_mul_left (x ^ k) h1
      have h2 : x ^ k * x ^ 2 = x ^ (k + 2) := by rw [← pow_add]
      omega
    have hBz : (B : ℤ) = (x : ℤ) ^ 12 - (x : ℤ) ^ 10 + (x : ℤ) ^ 8 - (x : ℤ) ^ 6 +
        (x : ℤ) ^ 4 - (x : ℤ) ^ 2 + 1 := by
      dsimp only [B]
      have h10 : x ^ 10 ≤ x ^ 12 := hle_step 10
      have h6 : x ^ 6 ≤ x ^ 8 := hle_step 6
      have h2 : x ^ 2 ≤ x ^ 4 := hle_step 2
      zify [h10, h6, h2]
      ring
    have hAB : A * B = y ^ 2 := by
      have hfac_z : ((x : ℤ) ^ 2 + 1) * (B : ℤ) = (x : ℤ) ^ 14 + 1 := by rw [hBz]; ring
      have hfac : (x ^ 2 + 1) * B = x ^ 14 + 1 := by exact_mod_cast hfac_z
      have : 2 * (A * B) = 2 * y ^ 2 := by rw [← mul_assoc, ← hA, hfac, heq]
      omega
    have hcop : Nat.Coprime A B := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
      have hpA : p ∣ A := dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hpB : p ∣ B := dvd_trans hpg (Nat.gcd_dvd_right _ _)
      have hp_x2 : p ∣ (x ^ 2 + 1) := by rw [hA]; exact dvd_mul_of_dvd_right hpA 2
      have hp7 : (p : ℤ) ∣ 7 := by
        have hpAz : (p : ℤ) ∣ ((x : ℤ) ^ 2 + 1) := by exact_mod_cast hp_x2
        have hpBz : (p : ℤ) ∣ (B : ℤ) := by exact_mod_cast hpB
        have hid : (7 : ℤ) = (B : ℤ) - ((x : ℤ) ^ 2 + 1) *
            ((x : ℤ) ^ 10 - 2 * (x : ℤ) ^ 8 + 3 * (x : ℤ) ^ 6 - 4 * (x : ℤ) ^ 4 + 5 * (x : ℤ) ^ 2 - 6) := by
          rw [hBz]; ring
        rw [hid]; exact dvd_sub hpBz (dvd_mul_of_dvd_left hpAz _)
      have hp7N : p ∣ 7 := Int.ofNat_dvd.mp hp7
      have hp_eq7 : p = 7 := by
        have hle := Nat.le_of_dvd (by decide) hp7N
        have hge := hp.two_le
        have hne2 : p ≠ 2 := by intro h; subst h; norm_num at hp7N
        have hne3 : p ≠ 3 := by intro h; subst h; norm_num at hp7N
        have hne4 : p ≠ 4 := by intro h; subst h; exact absurd hp (by decide)
        have hne5 : p ≠ 5 := by intro h; subst h; norm_num at hp7N
        have hne6 : p ≠ 6 := by intro h; subst h; exact absurd hp (by decide)
        omega
      subst hp_eq7
      have hx2_mod7 : (x ^ 2) % 7 = 0 ∨ (x ^ 2) % 7 = 1 ∨ (x ^ 2) % 7 = 2 ∨ (x ^ 2) % 7 = 4 := by
        have hsq : (x ^ 2) % 7 = ((x % 7) * (x % 7)) % 7 := by rw [sq, Nat.mul_mod]
        have h07 : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
        rcases h07 with h | h | h | h | h | h | h <;> rw [h] at hsq <;> norm_num at hsq <;> omega
      have h0 : (x ^ 2 + 1) % 7 = 0 := Nat.mod_eq_zero_of_dvd hp_x2
      omega
    have hB_sq : (Nat.gcd B y) ^ 2 = B := nat_sq_right_of_coprime_mul_eq_sq hcop hAB
    set z := Nat.gcd B y
    have hx2z : (9 : ℤ) ≤ (x : ℤ) ^ 2 := by exact_mod_cast hx2_ge9
    have hx4z : 9 * (x : ℤ) ^ 2 ≤ (x : ℤ) ^ 4 := by
      have h := mul_le_mul_of_nonneg_right hx2z (by positivity : (0 : ℤ) ≤ (x : ℤ) ^ 2)
      have h4 : (x : ℤ) ^ 2 * (x : ℤ) ^ 2 = (x : ℤ) ^ 4 := by ring
      linarith
    have hx6z : 9 * (x : ℤ) ^ 4 ≤ (x : ℤ) ^ 6 := by
      have h := mul_le_mul_of_nonneg_right hx2z (by positivity : (0 : ℤ) ≤ (x : ℤ) ^ 4)
      have h6 : (x : ℤ) ^ 2 * (x : ℤ) ^ 4 = (x : ℤ) ^ 6 := by ring
      linarith
    have hbase_le : 4 * x ^ 4 + 3 ≤ 8 * x ^ 6 + 3 * x ^ 2 := by
      have h1 : (4 * (x : ℤ) ^ 4 + 3) ≤ 8 * (x : ℤ) ^ 6 + 3 * (x : ℤ) ^ 2 := by linarith
      exact_mod_cast h1
    set M := 8 * x ^ 6 + 3 * x ^ 2 - (4 * x ^ 4 + 3)
    have hMz : (M : ℤ) = 8 * (x : ℤ) ^ 6 - 4 * (x : ℤ) ^ 4 + 3 * (x : ℤ) ^ 2 - 3 := by
      dsimp only [M]
      zify [hbase_le]
      ring
    have h1 : M ^ 2 < (8 * z) ^ 2 := by
      have h64z : (8 * z) ^ 2 = 64 * B := by rw [← hB_sq]; ring
      rw [h64z]
      zify
      rw [hMz, hBz]
      have hdiff : 64 * ((x : ℤ) ^ 12 - (x : ℤ) ^ 10 + (x : ℤ) ^ 8 - (x : ℤ) ^ 6 +
          (x : ℤ) ^ 4 - (x : ℤ) ^ 2 + 1) -
          (8 * (x : ℤ) ^ 6 - 4 * (x : ℤ) ^ 4 + 3 * (x : ℤ) ^ 2 - 3) ^ 2 =
          8 * (x : ℤ) ^ 6 + 31 * (x : ℤ) ^ 4 - 46 * (x : ℤ) ^ 2 + 55 := by ring
      linarith
    have h2 : (8 * z) ^ 2 < (M + 1) ^ 2 := by
      have h64z : (8 * z) ^ 2 = 64 * B := by rw [← hB_sq]; ring
      rw [h64z]
      zify
      rw [hMz, hBz]
      have hdiff : (8 * (x : ℤ) ^ 6 - 4 * (x : ℤ) ^ 4 + 3 * (x : ℤ) ^ 2 - 3 + 1) ^ 2 -
          64 * ((x : ℤ) ^ 12 - (x : ℤ) ^ 10 + (x : ℤ) ^ 8 - (x : ℤ) ^ 6 +
          (x : ℤ) ^ 4 - (x : ℤ) ^ 2 + 1) =
          8 * (x : ℤ) ^ 6 - 39 * (x : ℤ) ^ 4 + 52 * (x : ℤ) ^ 2 - 60 := by ring
      linarith
    exact no_sq_strictly_between h1 h2

end CuadradosMagicos3x3.Nivel3.Seccion8_163

#print axioms CuadradosMagicos3x3.Nivel3.Seccion8_163.cierre_hipotenusa_potencia_primo_e_impar_y_mul7_sector_mixto_c2_8_163
