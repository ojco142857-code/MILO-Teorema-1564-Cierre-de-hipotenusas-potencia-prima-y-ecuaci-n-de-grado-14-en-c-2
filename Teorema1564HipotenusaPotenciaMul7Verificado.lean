import Teorema1564HipotenusaPotenciaMul7
import Mathlib.Tactic.NormNum.Prime

/-!
# Logro #38 — Verificación ampliada del Teorema #1564 de MILO

Incluye cuatro motores estructurales sobre `cierre_hipotenusa_potencia_primo_e_impar_y_mul7_sector_mixto_c2_8_163`:
1. `corolario_exponente_potencia_de_dos_1564`: si `2 * p^k = q^(2 * e) + 1` con `q ≥ 3` impar y `p` primo,
   entonces `e` no tiene ningún divisor primo impar y por tanto `e = 2 ^ m` para algún `m : ℕ`.
2. `certificado_brecha_runge_1564`: identidades polinómicas exactas y cotas cuantitativas óptimas
   `64 B - M^2 ≥ 7984` y `(M + 1)^2 - 64 B ≥ 3081` para todo `x ≥ 3` (alcanzadas en `x = 3`).
3. `necesidad_hipotesis_y_fronteras_1564`: testigos explícitos que muestran que `H = p^k` sí tiene
   soluciones primas cuando `e = 2^m` (`H = 5, 41, 13, 1201`) y que `2 y^2 = x^14 + 1` sí tiene la
   solución trivial `(x, y) = (1, 1)` cuando se omite `3 ≤ x`.
4. `testigos_zsigmondy_parte1_1564`: factorizaciones certificadas de los primeros casos de la Parte (1),
   incluyendo el caso no ramificado (`q = 3, t = 3`, `H = 5 * 73`) y el caso ramificado `t ∣ (x + 1)`
   (`q = 3, t = 5`, `H = 5^2 * 1181` con `gcd(B, 10) = 5` y `5^2 ∤ B`).
-/

namespace MILO.Logro38.Teorema1564

open CuadradosMagicos3x3.Nivel3.Seccion8_163

private lemma eq_pow_two_of_no_odd_prime_dvd :
    ∀ e : ℕ, 1 ≤ e → (∀ t : ℕ, t.Prime → t % 2 = 1 → ¬ (t ∣ e)) → ∃ m : ℕ, e = 2 ^ m := by
  intro e
  induction e using Nat.strongRecOn with
  | ind n ih =>
    intro hn hno
    by_cases hn1 : n = 1
    · exact ⟨0, by simp [hn1]⟩
    · have h2dvd : 2 ∣ n := by
        obtain ⟨t, ht, htn⟩ := Nat.exists_prime_and_dvd hn1
        by_cases ht2 : t = 2
        · rwa [ht2] at htn
        · have ht_odd : t % 2 = 1 := by
            have hge := ht.two_le
            have hne : t % 2 ≠ 0 := by
              intro h0
              have hd2 : 2 ∣ t := Nat.dvd_of_mod_eq_zero h0
              have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two ht).mp hd2
              exact ht2 this.symm
            omega
          exact absurd htn (hno t ht ht_odd)
      rcases h2dvd with ⟨k, hk⟩
      have hk_pos : 1 ≤ k := by omega
      have hk_lt : k < n := by omega
      have hno_k : ∀ t : ℕ, t.Prime → t % 2 = 1 → ¬ (t ∣ k) := by
        intro t ht ht_odd htk
        exact hno t ht ht_odd (by rw [hk]; exact dvd_mul_of_dvd_right htk 2)
      obtain ⟨m, hm⟩ := ih k hk_lt hk_pos hno_k
      exact ⟨m + 1, by rw [hk, hm, pow_succ, mul_comm]⟩

/-- Motor 1: Si `2 * p^k = q^(2 * e) + 1` con `q ≥ 3` impar, `e ≥ 1` y `p` primo, entonces `e` es una
    potencia exacta de `2` (`∃ m, e = 2 ^ m`). -/
theorem corolario_exponente_potencia_de_dos_1564
    (q e p k : ℕ) (hq : 3 ≤ q) (hq_odd : q % 2 = 1) (he : 1 ≤ e) (hp : p.Prime)
    (heq : 2 * p ^ k = q ^ (2 * e) + 1) :
    ∃ m : ℕ, e = 2 ^ m := by
  apply eq_pow_two_of_no_odd_prime_dvd e he
  intro t ht ht_odd hte
  rcases hte with ⟨j, hj⟩
  have hj_pos : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0, mul_zero] at hj
    omega
  have h2e : 2 * e = 2 * j * t := by rw [hj]; ring
  have h2H : 2 * p ^ k = q ^ (2 * j * t) + 1 := by rwa [h2e] at heq
  have hno := (cierre_hipotenusa_potencia_primo_e_impar_y_mul7_sector_mixto_c2_8_163.1
    q j t (p ^ k) hq hq_odd hj_pos ht ht_odd h2H).2 p k hp
  exact hno rfl

/-- Motor 2: Certificado cuantitativo de la brecha polinómica de Runge en `64 B` para todo entero `x ≥ 3`:
    `64 B - M^2 ≥ 7984` y `(M + 1)^2 - 64 B ≥ 3081` (ambas cotas exactas alcanzadas en `x = 3`). -/
theorem certificado_brecha_runge_1564 (x : ℤ) (hx : 3 ≤ x) :
    let B : ℤ := x ^ 12 - x ^ 10 + x ^ 8 - x ^ 6 + x ^ 4 - x ^ 2 + 1
    let M : ℤ := 8 * x ^ 6 - 4 * x ^ 4 + 3 * x ^ 2 - 3
    (64 * B - M ^ 2 = 8 * x ^ 6 + 31 * x ^ 4 - 46 * x ^ 2 + 55) ∧
    ((M + 1) ^ 2 - 64 * B = 8 * x ^ 6 - 39 * x ^ 4 + 52 * x ^ 2 - 60) ∧
    7984 ≤ 64 * B - M ^ 2 ∧
    3081 ≤ (M + 1) ^ 2 - 64 * B := by
  dsimp only
  have h1 : 64 * (x ^ 12 - x ^ 10 + x ^ 8 - x ^ 6 + x ^ 4 - x ^ 2 + 1) -
      (8 * x ^ 6 - 4 * x ^ 4 + 3 * x ^ 2 - 3) ^ 2 =
      8 * x ^ 6 + 31 * x ^ 4 - 46 * x ^ 2 + 55 := by ring
  have h2 : (8 * x ^ 6 - 4 * x ^ 4 + 3 * x ^ 2 - 3 + 1) ^ 2 -
      64 * (x ^ 12 - x ^ 10 + x ^ 8 - x ^ 6 + x ^ 4 - x ^ 2 + 1) =
      8 * x ^ 6 - 39 * x ^ 4 + 52 * x ^ 2 - 60 := by ring
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h1]
    have hx2 : 9 ≤ x ^ 2 := by nlinarith
    have hdiff : (8 * x ^ 6 + 31 * x ^ 4 - 46 * x ^ 2 + 55) - 7984 =
        (x ^ 2 - 9) * (8 * x ^ 4 + 103 * x ^ 2 + 881) := by ring
    have hpos : 0 ≤ (x ^ 2 - 9) * (8 * x ^ 4 + 103 * x ^ 2 + 881) := by
      have hA : 0 ≤ x ^ 2 - 9 := by linarith
      have hB : 0 ≤ 8 * x ^ 4 + 103 * x ^ 2 + 881 := by positivity
      exact mul_nonneg hA hB
    linarith
  · rw [h2]
    have hx2 : 9 ≤ x ^ 2 := by nlinarith
    have hdiff : (8 * x ^ 6 - 39 * x ^ 4 + 52 * x ^ 2 - 60) - 3081 =
        (x ^ 2 - 9) * (8 * x ^ 4 + 33 * x ^ 2 + 349) := by ring
    have hpos : 0 ≤ (x ^ 2 - 9) * (8 * x ^ 4 + 33 * x ^ 2 + 349) := by
      have hA : 0 ≤ x ^ 2 - 9 := by linarith
      have hB : 0 ≤ 8 * x ^ 4 + 33 * x ^ 2 + 349 := by positivity
      exact mul_nonneg hA hB
    linarith

/-- Motor 3: Necesidad estricta de las hipótesis en ambas partes del Teorema #1564:
    (a) sin factor primo impar en `e` (`e = 2^m`), existen hipotenusas primas `H = 5, 41, 13, 1201`;
    (b) sin `3 ≤ x` en `2 y^2 = x^14 + 1`, existe la solución exacta `(x, y) = (1, 1)`. -/
theorem necesidad_hipotesis_y_fronteras_1564 :
    (Nat.Prime 5 ∧ 2 * 5 = 3 ^ (2 * 1) + 1) ∧
    (Nat.Prime 41 ∧ 2 * 41 = 3 ^ (2 * 2) + 1) ∧
    (Nat.Prime 13 ∧ 2 * 13 = 5 ^ (2 * 1) + 1) ∧
    (Nat.Prime 1201 ∧ 2 * 1201 = 7 ^ (2 * 2) + 1) ∧
    (1 % 2 = 1 ∧ 2 * 1 ^ 2 = 1 ^ 14 + 1) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- Motor 4: Testigos explícitos de la Parte (1) del Teorema #1564, cubriendo tanto el caso no ramificado
    (`q = 3, t = 3`: `H = 365 = 5 * 73`; `q = 5, t = 3`: `H = 7813 = 13 * 601`) como el caso ramificado
    `t ∣ (x + 1)` (`q = 3, t = 5`: `H = 29525 = 5^2 * 1181`, `gcd(5905, 10) = 5` y `¬ (25 ∣ 5905)`). -/
theorem testigos_zsigmondy_parte1_1564 :
    (2 * 365 = 3 ^ (2 * 1 * 3) + 1 ∧ Nat.Prime 5 ∧ Nat.Prime 73 ∧ 365 = 5 * 73) ∧
    (2 * 29525 = 3 ^ (2 * 1 * 5) + 1 ∧ Nat.Prime 5 ∧ Nat.Prime 1181 ∧ 29525 = 5 ^ 2 * 1181 ∧
      Nat.gcd 5905 10 = 5 ∧ ¬ (25 ∣ 5905)) ∧
    (2 * 7813 = 5 ^ (2 * 1 * 3) + 1 ∧ Nat.Prime 13 ∧ Nat.Prime 601 ∧ 7813 = 13 * 601) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- Teorema Maestro del Logro #38 (Teorema #1564 de MILO). -/
theorem teorema_maestro_1564_hipotenusa_potencia_mul7 :
    ((∀ (q j t H : ℕ), 3 ≤ q → q % 2 = 1 → 1 ≤ j → t.Prime → t % 2 = 1 →
        2 * H = q ^ (2 * j * t) + 1 →
        (∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ p1 ≠ p2 ∧ p1 ∣ H ∧ p2 ∣ H) ∧
        (∀ (p k : ℕ), p.Prime → H ≠ p ^ k)) ∧
     (∀ (x y : ℕ), 3 ≤ x → x % 2 = 1 → 2 * y ^ 2 = x ^ 14 + 1 → False)) ∧
    (∀ (q e p k : ℕ), 3 ≤ q → q % 2 = 1 → 1 ≤ e → p.Prime →
      2 * p ^ k = q ^ (2 * e) + 1 → ∃ m : ℕ, e = 2 ^ m) ∧
    (∀ x : ℤ, 3 ≤ x →
      let B : ℤ := x ^ 12 - x ^ 10 + x ^ 8 - x ^ 6 + x ^ 4 - x ^ 2 + 1
      let M : ℤ := 8 * x ^ 6 - 4 * x ^ 4 + 3 * x ^ 2 - 3
      7984 ≤ 64 * B - M ^ 2 ∧ 3081 ≤ (M + 1) ^ 2 - 64 * B) ∧
    ((Nat.Prime 41 ∧ 2 * 41 = 3 ^ (2 * 2) + 1) ∧ (2 * 1 ^ 2 = 1 ^ 14 + 1)) := by
  refine ⟨cierre_hipotenusa_potencia_primo_e_impar_y_mul7_sector_mixto_c2_8_163,
    corolario_exponente_potencia_de_dos_1564, ?_, ?_⟩
  · intro x hx
    have h := certificado_brecha_runge_1564 x hx
    exact ⟨h.2.2.1, h.2.2.2⟩
  · exact ⟨necesidad_hipotesis_y_fronteras_1564.2.1, necesidad_hipotesis_y_fronteras_1564.2.2.2.2.2⟩

end MILO.Logro38.Teorema1564

#print axioms CuadradosMagicos3x3.Nivel3.Seccion8_163.cierre_hipotenusa_potencia_primo_e_impar_y_mul7_sector_mixto_c2_8_163
#print axioms MILO.Logro38.Teorema1564.corolario_exponente_potencia_de_dos_1564
#print axioms MILO.Logro38.Teorema1564.certificado_brecha_runge_1564
#print axioms MILO.Logro38.Teorema1564.necesidad_hipotesis_y_fronteras_1564
#print axioms MILO.Logro38.Teorema1564.testigos_zsigmondy_parte1_1564
#print axioms MILO.Logro38.Teorema1564.teorema_maestro_1564_hipotenusa_potencia_mul7
