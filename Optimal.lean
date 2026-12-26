/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted with the mathematics, proof and implementation.
-/
import TwoRates
import Degree42
import Mathlib.Analysis.Real.Sqrt

namespace CyclotomicGap

noncomputable def rho := (3:ℝ) - Real.sqrt (40-72*Real.sqrt (3/11))
noncomputable def beta := 46/rho

theorem rho_spec :
    1.45 < rho ∧ rho < 1.46 ∧
    11*(16-(3-rho)^2)*(64-(3-rho)^2) = 9216 := by
  let t := Real.sqrt (3/11)
  have ht : t^2 = 3/11 := Real.sq_sqrt (by norm_num)
  have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
  have hl : 0.52223296 ≤ t := by nlinarith
  have hu : t ≤ 0.52223298 := by nlinarith
  let u := Real.sqrt (40-72*t)
  have hu₂ : u^2 = 40-72*t := Real.sq_sqrt (by linarith)
  have hu₀ : 0 ≤ u := Real.sqrt_nonneg _
  have h₁ : 1.54894 ≤ u := by nlinarith
  have h₂ : u ≤ 1.54895 := by nlinarith
  have hr : rho = 3-u := rfl
  rw [hr]
  refine ⟨by linarith, by linarith, ?_⟩
  rw [show (3:ℝ)-(3-u)=u by ring,hu₂]
  linear_combination 57024 * ht

theorem beta_spec : 0 < beta ∧ beta < 32 ∧ beta*rho = 46 := by
  have hl := rho_spec.1
  have hp : 0 < rho := by linarith
  unfold beta
  exact ⟨by positivity, (div_lt_iff₀ hp).mpr (by linarith), div_mul_cancel₀ _ hp.ne'⟩

/-- r marks in all, h of them above 1. There are a and b extra simple
points over 0 and 1, respectively. The last three premises record the
one-pole exclusions established in the note, Degree42.lean and extra.py. -/
structure Shape (r h a b D q : ℕ) : Prop where
  size : 3 ≤ r
  marked : h ≤ r
  poles : 1 ≤ q
  count : D+12+h = 4*r+4*a+3*b+6*q
  extra : r = 12 → q = 1 → 1 ≤ a+b
  plain : r = 12 → q = 1 → h = 0 → 2 ≤ a+b
  mixed : r = 12 → q = 1 → h = 1 → 4 ≤ 4*a+3*b

/-- The integrated estimates. G is the excess over the first-layer
normalization R, and V is the measure of the double-layer set.
The passage from the profiles to these estimates is in Proof.md. -/
structure Integrated (r h : ℕ) (G V : ℝ) : Prop where
  pos : 0 < G
  mass : 0 ≤ V
  ordinary : r ≠ 12 → 32*G ≤ (4*r-(h:ℝ)-7)*V
  low : r = 12 → h ≤ 6 → 6*G ≤ ((6-(h:ℝ))*rho + 17*h/16)*V
  high : r = 12 → 6 ≤ h → 6*G ≤ ((12-(h:ℝ))*17/16 + (h-6))*V

theorem model_optimal {r h a b D q : ℕ} {G V : ℝ}
    (c : Shape r h a b D q) (e : Integrated r h G V) :
    beta ≤ ((D:ℝ)-q)*V/G ∧
      (beta = ((D:ℝ)-q)*V/G → r=12 ∧ h=0 ∧ a=0 ∧ b=0 ∧ D=48 ∧ q=2) := by
  obtain ⟨hb,h32,hbr⟩ := beta_spec
  obtain ⟨hr,hh,hq,hc,he,hp,hm⟩ := c
  obtain ⟨hg,hv,ho,hl,hu⟩ := e
  have strict : beta*G < ((D:ℝ)-q)*V →
      beta ≤ ((D:ℝ)-q)*V/G ∧
        (beta = ((D:ℝ)-q)*V/G → r=12 ∧ h=0 ∧ a=0 ∧ b=0 ∧ D=48 ∧ q=2) :=
    fun ht ↦ ⟨((lt_div_iff₀ hg).mpr ht).le,fun h ↦ False.elim (((lt_div_iff₀ hg).mpr ht).ne h)⟩
  by_cases ht : r = 12
  · have hv' : 0 < V := by
      by_contra! hzero
      have hz := le_antisymm hzero hv
      subst V
      by_cases hj : h ≤ 6
      · specialize hl ht hj; linarith
      · specialize hu ht (by omega); linarith
    by_cases hj : h ≤ 6
    · specialize hl ht hj
      by_cases hz : h = 0
      · subst h
        have hgain : beta*G ≤ 46*V := by
          have hx := mul_le_mul_of_nonneg_left hl hb.le
          rw [← hbr]
          push_cast at hx
          linarith only [hx]
        have hD : 46 ≤ (D:ℝ)-q := by
          have ht' : 46+q ≤ D := by omega
          linarith [show (46:ℝ)+q ≤ D by exact_mod_cast ht']
        refine ⟨(le_div_iff₀ hg).mpr (hgain.trans (mul_le_mul_of_nonneg_right hD hv)), ?_⟩
        intro hx
        have heq : 46+q=D := by
          by_contra hn
          have hlt : 46+q<D := by omega
          have hy : 46 < (D:ℝ)-q := by
            linarith [show (46:ℝ)+q < D by exact_mod_cast hlt]
          exact (lt_of_le_of_lt hgain (mul_lt_mul_of_pos_right hy hv')).ne
            ((eq_div_iff hg.ne').mp hx)
        omega
      apply strict
      have hD : 46-2*(h:ℝ) ≤ (D:ℝ)-q := by
        have hnat : 46+q ≤ D+2*h := by omega
        linarith [show (46:ℝ)+q ≤ D+2*(h:ℝ) by exact_mod_cast hnat]
      have hpos : 0 < (h:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
      have hx := mul_le_mul_of_nonneg_left hl hb.le
      have hy : beta*((6-(h:ℝ))*rho + 17*h/16) < 6*(46-2*(h:ℝ)) := by
        linear_combination (6-(h:ℝ))*hbr + (17*(h:ℝ)/16)*h32
      have hstrict := mul_lt_mul_of_pos_right hy hv'
      linarith only [hx,hstrict,mul_le_mul_of_nonneg_right hD hv]
    · apply strict
      specialize hu ht (by omega)
      have hD : 216-2*(h:ℝ) ≤ 6*((D:ℝ)-q) := by
        have hnat : 216+6*q ≤ 6*D+2*h := by omega
        linarith [show (216:ℝ)+6*q ≤ 6*D+2*(h:ℝ) by exact_mod_cast hnat]
      have hx := mul_le_mul_of_nonneg_left hu hb.le
      have hy : beta*((12-(h:ℝ))*17/16 + (h-6)) < 216-2*(h:ℝ) := by
        have hle : (h:ℝ) ≤ 12 := by exact_mod_cast (show h ≤ 12 by omega)
        have hpos : 0 < 27/4-(h:ℝ)/16 := by linarith
        linarith only [mul_lt_mul_of_pos_left h32 hpos]
      have hstrict := mul_lt_mul_of_pos_right hy hv'
      linarith only [hx,hstrict,mul_le_mul_of_nonneg_right hD hv]
  · apply strict
    have hD : 4*(r:ℝ)-h-7 ≤ (D:ℝ)-q := by
      have hnat : 4*r+q ≤ D+h+7 := by omega
      linarith [show 4*(r:ℝ)+q ≤ D+h+7 by exact_mod_cast hnat]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h32 hg)
      ((ho ht).trans (mul_le_mul_of_nonneg_right hD hv))

theorem quartic_identity {K : Type*} [CommRing K] (T : K) :
    (T-1)*(T-9)^3+64*T^3 = (T^2+18*T-27)^2 := by ring

/-- The arithmetic data of the sharp profile, normalized by V = 1. -/
theorem sharp_data :
    Shape 12 0 0 0 48 2 ∧ Integrated 12 0 rho 1 ∧
    beta = ((48:ℝ)-2)*1/rho := by
  refine ⟨?_, ?_, by unfold beta; norm_num⟩
  · constructor <;> omega
  · constructor
    · linarith [rho_spec.1]
    · norm_num
    · intro h; contradiction
    · intro _ _; norm_num
    · intro _ h; contradiction

end CyclotomicGap
