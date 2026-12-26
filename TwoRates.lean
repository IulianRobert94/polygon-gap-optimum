/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted with the mathematics, proof and implementation.
-/
import Polygon

namespace CyclotomicGap

/-!
The tables use only integer arithmetic. A point (n,d) stands for the frequency
u = n/d. A product (N,D) stands for N/D. See the note for the reduction of
the two-rate integral to products and the interpolation error between nodes.
-/

/-- Heights 4/6 for an A-mark and 3/6 for a B-mark. -/
def cap (a : Bool) : ℕ := if a then 4 else 3

/-- 96 times the coefficient of the double layer in the upper bound. -/
def budget (r : ℕ) (a b : Bool) : ℕ :=
  if r = 12 then (if a || b then 102 else 96)
  else 3*((r/2)*(cap a+cap b)-7)

private def insertKnot (u : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [u]
  | v::vs => if u.1*v.2 ≤ v.1*u.2 then u::v::vs else v::insertKnot u vs

/-- Breakpoints of the two triangular profiles with t = k/16, on [0,3]. -/
def knots (k : ℕ) (a b : Bool) : List (ℕ × ℕ) :=
  let base := [(0,1),(cap a,6),(1,1),(12-cap a,6),(3,1)]
  let ext := [(16*cap b,6*k),(16,k),(16*(12-cap b),6*k)]
  ext.foldr (fun p ps ↦ if p.1 < 3*p.2 then insertKnot p ps else ps) base

private def oneVal (u d : ℤ) := min (3*u) (96*d-3*u)
private def twoVal (a : Bool) (u d : ℤ) :=
  min (16*(cap a : ℤ)*d) (min (6*u) (192*d-6*u))

/-- The numerators of F₁ and F₂−F₁ with denominator 96d. -/
def values (r k n d : ℕ) (a b : Bool) : ℤ × ℤ :=
  let g : ℤ := r/2
  let v : ℤ := 16*n
  let w : ℤ := k*n
  let f := g*(oneVal v d + oneVal w d) - 96*d
  let h := g*(twoVal a v d + twoVal b w d) - (192+(budget r a b : ℤ))*d
  (f,h-f)

/-- The exponentiated positive-part integral on a single affine segment. -/
def arc (g n d m e : ℕ) (a b : ℤ) : ℕ × ℕ :=
  if m*d ≤ n*e ∨ (a ≤ 0 ∧ b ≤ 0) then (1,1) else
  let Y := b*d-a*e
  let X := b*n-a*m
  let s := Y.natAbs / (3*g*(m*d-n*e))
  let p := if a < 0 then (m*Y.natAbs,e*X.natAbs)
    else if b < 0 then (n*Y.natAbs,d*X.natAbs)
    else if Y < 0 then (n*e,m*d) else (m*d,n*e)
  (p.1^s,p.2^s)

def nodeProduct (r k : ℕ) (a b : Bool) : List (ℕ × ℕ) → ℕ × ℕ
  | (n,d)::(m,e)::rest =>
    let u := values r k n d a b
    let v := values r k m e a b
    let x := arc (r/2) n d m e u.1 v.1
    let y := arc (r/2) n d m e u.2 v.2
    let z := nodeProduct r k a b ((m,e)::rest)
    (x.1*y.1*z.1,x.2*y.2*z.2)
  | _ => (1,1)

/-- The prime-power exceptions give a pair of conjugate charges. -/
def pairCost (r : ℕ) : ℕ × ℕ :=
  if r = 4 ∨ r = 8 then (4,1)
  else if r = 10 then (5,5)
  else if r = 12 then (1,1)
  else if r = 14 then (7,7)
  else if r = 22 then (11,11)
  else (3,3)

/-- The number of corners that could move across a segment. -/
def corners (i : ℕ) (b : Bool) : ℕ :=
  if 18*(i+1) ≤ 16*cap b then 0
  else if 18*(i+1) ≤ 96 then 1
  else if 18*(i+1) ≤ 16*(12-cap b) then 2
  else 3

def nodeOK (r k : ℕ) (a b : Bool) : Prop :=
  let c := pairCost r
  let p := nodeProduct r k a b (knots k a b)
  let x := p.1^2 * c.1^16
  let y := p.2^2 * 2^(r.totient*(16+k)) * c.2^k
  let test (i : ℕ) := x*(i+1)^(corners i b) ≤ y*i^(corners i b)
  0 < p.1 ∧ 0 < p.2 ∧ test (k-1) ∧ (k = 16 ∨ test k)

instance (r k : ℕ) (a b : Bool) : Decidable (nodeOK r k a b) := by
  unfold nodeOK
  infer_instance

def pairAdmitted (r : ℕ) (a b : Bool) : Prop :=
  Split r ∨ (r = 12 ∧ ¬(a = true ∧ b = true))

instance (r : ℕ) (a b : Bool) : Decidable (pairAdmitted r a b) := by
  unfold pairAdmitted
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
private theorem node_table :
    ∀ x : Fin 23, ∀ a b : Bool, pairAdmitted x.val a b →
      ∀ i : Fin 17, nodeOK x.val i.val a b := by
  decide +kernel

theorem node_bounds {r k : ℕ} {a b : Bool}
    (h : pairAdmitted r a b) (hk : k ≤ 16) : nodeOK r k a b := by
  have hr : r < 23 := by simp [pairAdmitted,Split] at h; grind
  exact node_table ⟨r, hr⟩ a b h ⟨k,by omega⟩

end CyclotomicGap
