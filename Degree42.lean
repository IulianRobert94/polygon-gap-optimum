/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted with the mathematics, proof and implementation.
-/
import Obstruction
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Derivative

namespace CyclotomicGap

open Polynomial Finset
variable {K : Type*} [Field K]

noncomputable def polygon (w d : K) : K[X] :=
  C (1-w)*X^12 + C w*(X+1)^12 - C d

private theorem poly_top (w d : K) : (polygon w d).natDegree ≤ 12 := by
  apply (natDegree_sub_le _ _).trans
  refine max_le ?_ (by simp)
  apply (natDegree_add_le _ _).trans
  apply max_le
  · exact (natDegree_C_mul_le _ _).trans (by simp)
  · apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_pow, ← C_1, natDegree_X_add_C]

private theorem poly_coeff (w d : K) {i : ℕ} (hi : i ≤ 12) :
    (reflect 12 (polygon w d)).coeff i = polygonCoefficient w d i := by
  rw [coeff_reflect, revAt_le hi]
  unfold polygon polygonCoefficient
  rw [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C_mul, coeff_X_add_one_pow,
    Nat.choose_symm hi, coeff_C]
  by_cases h0 : i = 0
  · subst i; norm_num
  by_cases h12 : i = 12
  · subst i; norm_num
  simp [h0,h12,show 12-i ≠ 12 by omega,show 12-i ≠ 0 by omega,mul_comm]

private theorem rev_deriv {f : K[X]} {n : ℕ} (hf : f.natDegree ≤ n+1) (i : ℕ) :
    (reflect n (derivative f)).coeff i =
      ((n:K)+1-i) * (reflect (n+1) f).coeff i := by
  rw [coeff_reflect, coeff_reflect]
  by_cases hi : i ≤ n
  · rw [revAt_le hi,revAt_le (show i ≤ n+1 by omega),coeff_derivative,
        show n+1-i=n-i+1 by omega, Nat.cast_sub hi]
    ring
  rw [revAt_eq_self_of_lt (by omega : n < i), coeff_derivative,
      coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i+1),zero_mul]
  by_cases he : i = n+1
  · subst i; simp
  rw [revAt_eq_self_of_lt (by omega : n+1 < i),
      coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i),mul_zero]

private lemma coeff_mul_range (f g : K[X]) (j : ℕ) :
    (f*g).coeff j = ∑ i ∈ range (j+1), f.coeff i * g.coeff (j-i) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k ↦ f.coeff i * g.coeff k) j

variable [CharZero K]

private theorem derivative_id {L Q G : K[X]} {c : K}
    (hc : c ≠ 0) (hm : L.Monic) (hn : Q.Monic)
    (hl : L.natDegree = 10) (hq : Q.natDegree = 21)
    (H : Q^2 - C c = G*L^3) :
    derivative Q = C 21 * L^2 ∧
    C 42 * Q = L*derivative G + C 3*(derivative L*G) := by
  let T := L*derivative G + C 3*(derivative L*G)
  have he : 2*Q*derivative Q = L^2*T := by
    have hh := congrArg (fun p ↦ derivative p) H
    rw [derivative_sub,derivative_C,derivative_mul,derivative_pow,derivative_pow] at hh
    norm_num at hh
    rw [map_ofNat C 2] at hh
    unfold T
    linear_combination hh
  have hdiv : L^2 ∣ derivative Q := by
    refine ⟨C (2*c)⁻¹ * (Q*T - 2*G*L*derivative Q), ?_⟩
    have hcc : C (2*c)⁻¹ * (2*C c) = (1:K[X]) := by
      rw [← map_ofNat C 2, ← map_mul, ← map_mul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hc),map_one]
    calc
      derivative Q = (C (2*c)⁻¹ * (2*C c)) * derivative Q := by rw [hcc,one_mul]
      _ = _ := by
        linear_combination (C (2*c)⁻¹*Q)*he - (2*C (2*c)⁻¹*derivative Q)*H
  obtain ⟨R,hr⟩ := hdiv
  have hR : R ≠ 0 := by
    intro hz
    have hh := congrArg Polynomial.natDegree hr
    rw [natDegree_derivative,hq,hz,mul_zero,natDegree_zero] at hh
    contradiction
  have hR0 : R.natDegree = 0 := by
    have hh := congrArg Polynomial.natDegree hr
    rw [natDegree_derivative,hq,natDegree_mul (pow_ne_zero 2 hm.ne_zero) hR,
      natDegree_pow,hl] at hh
    omega
  have hRc : R = C 21 := by
    have hh := congrArg Polynomial.leadingCoeff hr
    rw [leadingCoeff_derivative,hq,hn.leadingCoeff,one_mul,leadingCoeff_mul,
      leadingCoeff_pow,hm.leadingCoeff,one_pow,one_mul] at hh
    rw [eq_C_of_natDegree_eq_zero hR0, ← hR0, coeff_natDegree, ← hh]
    norm_num
  have hd : derivative Q = C 21 * L^2 := by rw [hr,hRc,mul_comm]
  refine ⟨hd, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hm.ne_zero)
  change L^2*(C 42 * Q) = L^2*T
  rw [← he, hd, map_ofNat C 42, map_ofNat C 21]
  ring

/-- No polynomial Pell-type identity for a projectively regular twelve-gon with one pole. -/
theorem degree42_impossible {L Q : K[X]} {c w d : K}
    (hc : c ≠ 0) (hm : L.Monic) (hn : Q.Monic)
    (hl : L.natDegree = 10) (hq : Q.natDegree = 21)
    (hwd : (d = 0 ∧ w ≠ 0 ∧ w ≠ 1) ∨ (d = 1 ∧ w = 0)) :
    Q^2 - C c ≠ polygon w d * L^3 := by
  intro H
  obtain ⟨hd,hcQ⟩ := derivative_id hc hm hn hl hq H
  have hhL : L.natDegree ≤ 10 := hl.le
  have hhQ : Q.natDegree ≤ 21 := hq.le
  have hG := poly_top w d
  have hdL : (derivative L).natDegree ≤ 9 := by rw [natDegree_derivative,hl]
  have hdG : (derivative (polygon w d)).natDegree ≤ 11 := by rw [natDegree_derivative]; omega
  have hu : C 42 * reflect 21 Q =
      (reflect 10 L) * (reflect 11 (derivative (polygon w d))) +
       C 3 * ((reflect 9 (derivative L)) * (reflect 12 (polygon w d))) := by
    rw [← reflect_C_mul, hcQ, reflect_add, reflect_C_mul,
      ← reflect_mul _ _ hhL hdG, ← reflect_mul _ _ hdL hG]
  have hv : reflect 20 (derivative Q) = C 21 * (reflect 10 L * reflect 10 L) := by
    rw [hd,pow_two,reflect_C_mul,← reflect_mul _ _ hhL hhL]
  apply no_profile_42 (l := (reflect 10 L).coeff) hwd
  · rw [coeff_reflect, revAt_zero, ← hl, hm.coeff_natDegree]
  · rw [coeff_reflect, revAt_eq_self_of_lt (by decide : 10 < 11)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [coeff_reflect, revAt_eq_self_of_lt (by decide : 10 < 12)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  intro j _ hj
  have h1 := congrArg (fun p : K[X] ↦ p.coeff j) hu
  rw [coeff_C_mul,coeff_add,coeff_C_mul,coeff_mul_range,coeff_mul_range,mul_sum,
    ← sum_add_distrib] at h1
  have hs : (42:K) * (reflect 21 Q).coeff j =
      ∑ i ∈ range (j+1), (42-(j:K)-2*i) * (reflect 10 L).coeff i *
        polygonCoefficient w d (j-i) := by
    rw [h1]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hij := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hji : j-i ≤ 12 := by omega
    rw [rev_deriv (n := 11) hG,rev_deriv (n := 9) hhL,
      poly_coeff w d hji,Nat.cast_sub hij]
    norm_num
    ring
  have h2 := congrArg (fun p : K[X] ↦ p.coeff j) hv
  rw [rev_deriv (n := 20) hhQ,coeff_C_mul,coeff_mul_range] at h2
  rw [← hs]
  linear_combination 42 * h2

end CyclotomicGap
