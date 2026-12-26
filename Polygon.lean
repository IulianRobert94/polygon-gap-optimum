/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted with the mathematics, proof and implementation.
-/
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

open Finset

namespace CyclotomicGap

private lemma large_prime_product (s : Finset ℕ) (h : ∀ p ∈ s, 4 ≤ p) :
    (∏ p ∈ s, p)^2 ≤ (∏ p ∈ s, (p-1))^3 := by
  rw [← prod_pow, ← prod_pow]
  apply Finset.prod_le_prod
  intro p hp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (h p hp)
  rw [show 4 + k - 1 = k + 3 by omega]
  calc
    (4 + k)^2 ≤ (4 + k)^2 + (k^3 + 8*k^2 + 19*k + 11) := Nat.le_add_right _ _
    _ = (k + 3)^3 := by ring

private lemma odd_prime_product (s : Finset ℕ) (h : ∀ p ∈ s, 3 ≤ p) :
    8 * (∏ p ∈ s, p)^2 ≤ 9 * (∏ p ∈ s, (p-1))^3 := by
  by_cases h3 : 3 ∈ s
  · have hh := large_prime_product (s.erase 3) (by
      intro p hp
      obtain ⟨hne, hm⟩ := mem_erase.mp hp
      specialize h p hm
      omega)
    rw [← prod_erase_mul s (fun p ↦ p) h3, ← prod_erase_mul s (fun p ↦ p-1) h3]
    norm_num
    nlinarith
  · have hh := large_prime_product s (by
      intro p hp
      have hne : p ≠ 3 := by rintro rfl; contradiction
      specialize h p hp
      omega)
    omega

private lemma prime_product (s : Finset ℕ) (h : ∀ p ∈ s, 2 ≤ p) :
    2 * (∏ p ∈ s, p)^2 ≤ 9 * (∏ p ∈ s, (p-1))^3 := by
  by_cases h2 : 2 ∈ s
  · have hh := odd_prime_product (s.erase 2) (by
      intro p hp
      obtain ⟨hne, hm⟩ := mem_erase.mp hp
      specialize h p hm
      omega)
    rw [← prod_erase_mul s (fun p ↦ p) h2, ← prod_erase_mul s (fun p ↦ p-1) h2]
    norm_num
    nlinarith
  · have hh := odd_prime_product s (by
      intro p hp
      have hne : p ≠ 2 := by rintro rfl; contradiction
      specialize h p hp
      omega)
    omega

/-- An elementary uniform estimate, sharp at r = 6. -/
theorem totient_cubic (r : ℕ) : 2*r^2 ≤ 9*r.totient^3 := by
  by_cases hr : r = 0
  · simp [hr]
  let D := ∏ p ∈ r.primeFactors, (p-1)
  have hD : 0 < D := Finset.prod_pos fun p hp ↦
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have h := prime_product r.primeFactors fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
  have hd : D ≤ r.totient := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hr)
    calc
      r*D = r.totient * ∏ p ∈ r.primeFactors, p :=
        (Nat.totient_mul_prod_primeFactors r).symm
      _ ≤ r.totient * r := Nat.mul_le_mul_left _
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hr) (Nat.prod_primeFactors_dvd r))
      _ = r*r.totient := mul_comm _ _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < D^2 by positivity)
  calc
    D^2*(2*r^2) = 2*(r*D)^2 := by ring
    _ = 2*(r.totient * ∏ p ∈ r.primeFactors, p)^2 := by
        rw [Nat.totient_mul_prod_primeFactors]
    _ = r.totient^2 * (2*(∏ p ∈ r.primeFactors, p)^2) := by ring
    _ ≤ r.totient^2 * (9*D^3) := Nat.mul_le_mul_left _ h
    _ = D^2 * (9*r.totient^2 * D) := by ring
    _ ≤ D^2 * (9*r.totient^2 * r.totient) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
    _ = D^2*(9*r.totient^3) := by ring


private lemma exponential {m : ℕ} (hm : 13 ≤ m) : 96*m^5 < 4^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have h : (k + 1)^5 ≤ 4*k^5 := by
        obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show 12 ≤ k by omega)
        calc
          (12 + a + 1)^5 ≤ (12 + a + 1)^5 +
              (3*a^5 + 175*a^4 + 4070*a^3 + 47150*a^2 + 271915*a + 624035) :=
                Nat.le_add_right _ _
          _ = 4*(12 + a)^5 := by ring
      rw [pow_succ]
      calc
        96*(k+1)^5 ≤ 96*(4*k^5) := Nat.mul_le_mul_left _ h
        _ = 96*k^5*4 := by ring
        _ < 4^k*4 := Nat.mul_lt_mul_of_pos_right ih (by decide)

theorem tail {r : ℕ} (hr : 250 ≤ r) : 4*r^3 < 9*2^r.totient := by
  have hh := totient_cubic r
  let m := r.totient/2
  obtain ⟨k, hk⟩ := Nat.totient_even (show 2 < r by omega)
  have he : r.totient = 2*m := by unfold m; omega
  rw [he] at hh ⊢
  have h : r^2 ≤ 36*m^3 := by
    rw [mul_pow] at hh
    norm_num at hh
    omega
  have hm : 13 ≤ m := by
    by_contra! hsmall
    have hu := Nat.pow_le_pow_left (show m ≤ 12 by omega) 3
    have hl := Nat.pow_le_pow_left hr 2
    norm_num at hu hl
    omega
  have hr' : r ≤ 6*m^2 := by
    have hh' : r^2 ≤ (6*m^2)^2 := by
      calc
        _ ≤ 36*m^3 := h
        _ ≤ 36*m^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
        _ = _ := by ring
    nlinarith
  calc
    4*r^3 = 4*(r^2*r) := by ring
    _ ≤ 4*(36*m^3*(6*m^2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h hr')
    _ = 9*(96*m^5) := by ring
    _ < 9*4^m := Nat.mul_lt_mul_of_pos_left (exponential hm) (by decide)
    _ = 9*2^(2*m) := by rw [pow_mul]; rfl

private def smallPhi : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n =>
    if n ≤ 1 then n else
    let p := n.minFac
    let u := n/p
    (if p ∣ u then p else p-1) * smallPhi k u

private theorem phi_ok (k n : ℕ) (h : n < 2^(k+1)) :
    smallPhi k n = n.totient := by
  induction k generalizing n with
  | zero =>
    change n = _
    interval_cases n <;> simp
  | succ k ih =>
    rw [smallPhi]
    split_ifs with h1
    · interval_cases n <;> simp
    · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      have hd := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have h2 : n / n.minFac < 2^(k+1) := by
        have hle := Nat.mul_le_mul_right (n/n.minFac) hp.two_le
        rw [hd] at hle
        rw [pow_succ] at h
        omega
      simp only [ih _ h2]
      split
      · next hdiv =>
        exact (Nat.totient_mul_of_dvd hdiv).symm.trans (congrArg Nat.totient hd)
      · next hdiv =>
        exact (Nat.totient_mul_of_prime_of_not_dvd hp hdiv).symm.trans (congrArg Nat.totient hd)


/-- Numerator and denominator of the optimized uniform gain, before flag charges. -/
def num (r : ℕ) : ℕ :=
  if r = 3 then r^2 else
  if r < 11 then 32^4*r^6 else 4*32^2*r^4

def den (r : ℕ) : ℕ :=
  if r = 3 then 4*(r-1) else
  if r < 11 then
    9*(r-1)*(3*r+25)*(55*r-75)*(41*r+75)*(29*r-25)
  else
    81*(r-1)*(3*r+25)*(29*r-25)

/-- A convenient upper bound on the denominator of the squared flag charge. -/
def discount (r : ℕ) : ℕ :=
  if r ∈ ([12,15,20,24,28,30,36,42] : List ℕ) then 1
  else if r = 9 then 3
  else if r = 16 then 4
  else if r = 22 then 11
  else if r = 26 then 13
  else r

def Split (r : ℕ) : Prop := r ∈ ([4,6,8,10,14,18,22] : List ℕ)
instance (r : ℕ) : Decidable (Split r) := by unfold Split; infer_instance

private lemma coarse_bound {r : ℕ} (hr : 11 ≤ r) : 3*num r ≤ 2*(r*den r) := by
  simp only [num,den,ite_eq_right (show r ≠ 3 by omega),ite_eq_right (show ¬r < 11 by omega)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show 11+k-1 = 10+k by omega, show 29*(11+k)-25 = 294+29*k by omega]
  exact le_of_le_of_eq (Nat.le_add_right _ ((11+k)*
    (11268912 + 2455560*k + 150804*k^2 + 1806*k^3))) (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem finite_test :
    ∀ x : Fin 250, 3 ≤ x.val → x.val ≠ 12 → ¬Split x.val →
      (num x.val)^2 * discount x.val < (den x.val)^2 * 2^(smallPhi 7 x.val) := by
  decide +kernel

/-- All sizes, excluding the sharp case 12 and the seven two-rate cases. -/
theorem uniform_envelope {r : ℕ} (hr : 3 ≤ r) (ht : r ≠ 12) (hs : ¬Split r) :
    (num r)^2 * discount r < (den r)^2 * 2^r.totient := by
  by_cases h : r < 250
  · have hh := finite_test ⟨r,h⟩ hr ht hs
    change (num r)^2 * discount r < (den r)^2 * 2^(smallPhi 7 r) at hh
    rwa [phi_ok 7 r (by norm_num; omega)] at hh
  have hh : 250 ≤ r := by omega
  have he := tail hh
  have hn := coarse_bound (by omega : 11 ≤ r)
  have hd : 0 < den r := by
    simp only [den, ite_eq_right (show r ≠ 3 by omega), ite_eq_right (show ¬r < 11 by omega)]
    have h1 : 0 < r-1 := by omega
    have h2 : 0 < 29*r-25 := by omega
    positivity
  have hw : discount r ≤ r := by unfold discount; split_ifs <;> omega
  apply Nat.lt_of_mul_lt_mul_left (a := 9)
  calc
    9*((num r)^2 * discount r) = (3*num r)^2*discount r := by ring
    _ ≤ (2*(r*den r))^2*r := Nat.mul_le_mul (Nat.pow_le_pow_left hn 2) hw
    _ = (den r)^2*(4*r^3) := by ring
    _ < (den r)^2*(9*2^r.totient) := Nat.mul_lt_mul_of_pos_left he (by positivity)
    _ = 9*((den r)^2*2^r.totient) := by ring

end CyclotomicGap
