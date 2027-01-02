/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.Opposite
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.RingTheory.Idempotents
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# The triangular ring of a bimodule

Let `D` and `E` be rings and `M` an `(E, D)`-bimodule. The **triangular ring**
`TauCeti.TriangularRing D E M` consists of the lower triangular matrices `[[d, 0], [m, e]]` with
`d ∈ D`, `e ∈ E` and `m ∈ M`, multiplied by

`[[d, 0], [m, e]] * [[d', 0], [m', e']] = [[d * d', 0], [m d' + e m', e * e']]`.

The bimodule is read as an arrow from `D` to `E`: a left module over this ring is a left
`D`-module `X`, a left `E`-module `Y` and an `E`-linear map `M ⊗[D] X → Y`
(`TauCeti.TriangularRing.commaEquivalence`). So `D` is the *source* and `E` the *target*.

## Main definitions

* `TauCeti.TriangularRing D E M`: the triangular ring, with entries `source`, `target` and `arrow`.
* `TauCeti.TriangularRing.sourceHom`, `TauCeti.TriangularRing.targetHom`: the projections to the
  two diagonal entries, which are ring homomorphisms.
* `TauCeti.TriangularRing.diagonalHom`: the inclusion of the diagonal subring `D × E`.
* `TauCeti.TriangularRing.arrowHom`: the inclusion of the bimodule.
* `TauCeti.TriangularRing.sourceIdempotent`, `TauCeti.TriangularRing.targetIdempotent`: the two
  diagonal idempotents.

## Main results

* `TauCeti.TriangularRing.completeOrthogonalIdempotents`: the diagonal idempotents are orthogonal
  with sum `1`.
* `TauCeti.TriangularRing.arrowHom_mul_arrowHom`: the bimodule squares to zero.
* `TauCeti.TriangularRing.equivProd`: if `M = 0`, the triangular ring is `D × E`.

## Implementation notes

The ring is the trivial square-zero extension of `D × E` by `M`, where `D × E` acts on the left
through `E` and on the right through `D`. We transport the ring structure from
`TrivSqZeroExt` using these actions locally, so no global instance for the product acts on
an arbitrary bimodule. The three named entries give the coordinate formulas.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*,
  Cambridge University Press (1995), §III.2, p. 71.
-/

public section

open MulOpposite

namespace TauCeti

/-- The **triangular ring** of an `(E, D)`-bimodule `M`: the lower triangular matrices
`[[d, 0], [m, e]]` with `d ∈ D`, `e ∈ E` and `m ∈ M`. -/
@[ext]
structure TriangularRing (D E M : Type*) where
  /-- The diagonal entry at the source of the arrow. -/
  source : D
  /-- The diagonal entry at the target of the arrow. -/
  target : E
  /-- The entry below the diagonal. -/
  arrow : M

namespace TriangularRing

variable {D E M : Type*}

/-- A triangular matrix is determined by the triple of its entries. -/
theorem toTriple_injective :
    Function.Injective fun t : TriangularRing D E M ↦ (t.source, t.target, t.arrow) :=
  fun _ _ h ↦ TriangularRing.ext congr($h.1) congr($h.2.1) congr($h.2.2)

section

variable [Zero D] [Zero E] [Zero M]

instance : Zero (TriangularRing D E M) := ⟨⟨0, 0, 0⟩⟩

@[simp] theorem source_zero : (0 : TriangularRing D E M).source = 0 := (rfl)
@[simp] theorem target_zero : (0 : TriangularRing D E M).target = 0 := (rfl)
@[simp] theorem arrow_zero : (0 : TriangularRing D E M).arrow = 0 := (rfl)

end

section

variable [Add D] [Add E] [Add M]

instance : Add (TriangularRing D E M) :=
  ⟨fun s t ↦ ⟨s.source + t.source, s.target + t.target, s.arrow + t.arrow⟩⟩

variable (s t : TriangularRing D E M)

@[simp] theorem source_add : (s + t).source = s.source + t.source := (rfl)
@[simp] theorem target_add : (s + t).target = s.target + t.target := (rfl)
@[simp] theorem arrow_add : (s + t).arrow = s.arrow + t.arrow := (rfl)

end

section

variable [Neg D] [Neg E] [Neg M]

instance : Neg (TriangularRing D E M) := ⟨fun t ↦ ⟨-t.source, -t.target, -t.arrow⟩⟩

variable (t : TriangularRing D E M)

@[simp] theorem source_neg : (-t).source = -t.source := (rfl)
@[simp] theorem target_neg : (-t).target = -t.target := (rfl)
@[simp] theorem arrow_neg : (-t).arrow = -t.arrow := (rfl)

end

section

variable [Sub D] [Sub E] [Sub M]

instance : Sub (TriangularRing D E M) :=
  ⟨fun s t ↦ ⟨s.source - t.source, s.target - t.target, s.arrow - t.arrow⟩⟩

variable (s t : TriangularRing D E M)

@[simp] theorem source_sub : (s - t).source = s.source - t.source := (rfl)
@[simp] theorem target_sub : (s - t).target = s.target - t.target := (rfl)
@[simp] theorem arrow_sub : (s - t).arrow = s.arrow - t.arrow := (rfl)

end

section

variable [One D] [One E] [Zero M]

instance : One (TriangularRing D E M) := ⟨⟨1, 1, 0⟩⟩

@[simp] theorem source_one : (1 : TriangularRing D E M).source = 1 := (rfl)
@[simp] theorem target_one : (1 : TriangularRing D E M).target = 1 := (rfl)
@[simp] theorem arrow_one : (1 : TriangularRing D E M).arrow = 0 := (rfl)

end

section

variable [Mul D] [Mul E] [Add M] [SMul E M] [SMul Dᵐᵒᵖ M]

instance : Mul (TriangularRing D E M) :=
  ⟨fun s t ↦ ⟨s.source * t.source, s.target * t.target,
    s.target • t.arrow + op t.source • s.arrow⟩⟩

variable (s t : TriangularRing D E M)

@[simp] theorem source_mul : (s * t).source = s.source * t.source := (rfl)
@[simp] theorem target_mul : (s * t).target = s.target * t.target := (rfl)
@[simp] theorem arrow_mul :
    (s * t).arrow = s.target • t.arrow + op t.source • s.arrow := (rfl)

end

instance [SMul ℕ D] [SMul ℕ E] [SMul ℕ M] : SMul ℕ (TriangularRing D E M) :=
  ⟨fun n t ↦ ⟨n • t.source, n • t.target, n • t.arrow⟩⟩

instance [SMul ℤ D] [SMul ℤ E] [SMul ℤ M] : SMul ℤ (TriangularRing D E M) :=
  ⟨fun n t ↦ ⟨n • t.source, n • t.target, n • t.arrow⟩⟩

instance [AddMonoid D] [AddMonoid E] [AddMonoid M] : AddMonoid (TriangularRing D E M) :=
  toTriple_injective.addMonoid _ rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

instance [AddCommMonoid D] [AddCommMonoid E] [AddCommMonoid M] :
    AddCommMonoid (TriangularRing D E M) :=
  toTriple_injective.addCommMonoid _ rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

instance [AddCommGroup D] [AddCommGroup E] [AddCommGroup M] :
    AddCommGroup (TriangularRing D E M) :=
  toTriple_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

section

variable [AddMonoid D] [AddMonoid E] [AddMonoid M]

variable (D E) in
/-- The inclusion of the bimodule as the matrices with zero diagonal. -/
def arrowHom : M →+ TriangularRing D E M where
  toFun m := ⟨0, 0, m⟩
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

@[simp] theorem source_arrowHom (m : M) : (arrowHom D E m).source = 0 := (rfl)
@[simp] theorem target_arrowHom (m : M) : (arrowHom D E m).target = 0 := (rfl)
@[simp] theorem arrow_arrowHom (m : M) : (arrowHom D E m).arrow = m := (rfl)

end

/-- Diagonal and off-diagonal coordinates in the trivial square-zero extension. -/
@[expose]
def coords : TriangularRing D E M ≃ TrivSqZeroExt (D × E) M where
  toFun t := ((t.source, t.target), t.arrow)
  invFun x := ⟨x.fst.1, x.fst.2, x.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Semiring

variable [Semiring D] [Semiring E] [AddCommMonoid M] [Module E M] [Module Dᵐᵒᵖ M]
  [SMulCommClass E Dᵐᵒᵖ M] (s t : TriangularRing D E M)

local instance leftAction : Module (D × E) M := Module.compHom M (RingHom.snd D E)
local instance rightAction : Module (D × E)ᵐᵒᵖ M := Module.compHom M (RingHom.fst D E).op
local instance commuting : SMulCommClass (D × E) (D × E)ᵐᵒᵖ M :=
  ⟨fun p q m ↦ smul_comm p.2 (op q.unop.1) m⟩

instance : Semiring (TriangularRing D E M) := fast_instance% Equiv.semiring coords

/-- The projection to the source entry. -/
def sourceHom : TriangularRing D E M →+* D where
  toFun := source
  map_one' := source_one
  map_mul' := source_mul
  map_zero' := source_zero
  map_add' := source_add

@[simp] theorem sourceHom_apply : sourceHom t = t.source := (rfl)

/-- The projection to the target entry. -/
def targetHom : TriangularRing D E M →+* E where
  toFun := target
  map_one' := target_one
  map_mul' := target_mul
  map_zero' := target_zero
  map_add' := target_add

@[simp] theorem targetHom_apply : targetHom t = t.target := (rfl)

/-- The inclusion of the diagonal matrices. -/
def diagonalHom : D × E →+* TriangularRing D E M where
  toFun p := ⟨p.1, p.2, 0⟩
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

@[simp] theorem source_diagonalHom (p : D × E) :
    (diagonalHom p : TriangularRing D E M).source = p.1 := (rfl)
@[simp] theorem target_diagonalHom (p : D × E) :
    (diagonalHom p : TriangularRing D E M).target = p.2 := (rfl)
@[simp] theorem arrow_diagonalHom (p : D × E) :
    (diagonalHom p : TriangularRing D E M).arrow = 0 := (rfl)

/-- A triangular matrix is the sum of its diagonal and its entry below the diagonal. -/
theorem diagonalHom_add_arrowHom : diagonalHom (t.source, t.target) + arrowHom D E t.arrow = t := by
  ext <;> simp

omit [SMulCommClass E Dᵐᵒᵖ M] in
/-- The product of two matrices with zero diagonal is zero. -/
@[simp]
theorem arrowHom_mul_arrowHom (m m' : M) : arrowHom D E m * arrowHom D E m' = 0 := by
  -- Under the coordinate equivalence the arrow inclusion is inr.
  apply (coords (D := D) (E := E) (M := M)).injective
  exact TrivSqZeroExt.inr_mul_inr (D × E) m m'

/-- Multiplying on the left by a diagonal matrix acts through the target ring. -/
@[simp]
theorem diagonalHom_mul_arrowHom (p : D × E) (m : M) :
    diagonalHom p * arrowHom D E m = arrowHom D E (p.2 • m) := by
  apply (coords (D := D) (E := E) (M := M)).injective
  exact TrivSqZeroExt.inl_mul_inr p m

/-- Multiplying on the right by a diagonal matrix acts through the source ring. -/
@[simp]
theorem arrowHom_mul_diagonalHom (p : D × E) (m : M) :
    arrowHom D E m * diagonalHom p = arrowHom D E (op p.1 • m) := by
  apply (coords (D := D) (E := E) (M := M)).injective
  exact TrivSqZeroExt.inr_mul_inl p m

variable (D E M) in
/-- The diagonal idempotent `[[1, 0], [0, 0]]` at the source. -/
def sourceIdempotent : TriangularRing D E M := diagonalHom (1, 0)

variable (D E M) in
/-- The diagonal idempotent `[[0, 0], [0, 1]]` at the target. -/
def targetIdempotent : TriangularRing D E M := diagonalHom (0, 1)

variable (D E M) in
/-- The source idempotent is the diagonal matrix with entries `1` and `0`. -/
theorem sourceIdempotent_def : sourceIdempotent D E M = diagonalHom (1, 0) := (rfl)

variable (D E M) in
/-- The target idempotent is the diagonal matrix with entries `0` and `1`. -/
theorem targetIdempotent_def : targetIdempotent D E M = diagonalHom (0, 1) := (rfl)

@[simp] theorem source_sourceIdempotent : (sourceIdempotent D E M).source = 1 := (rfl)
@[simp] theorem target_sourceIdempotent : (sourceIdempotent D E M).target = 0 := (rfl)
@[simp] theorem arrow_sourceIdempotent : (sourceIdempotent D E M).arrow = 0 := (rfl)
@[simp] theorem source_targetIdempotent : (targetIdempotent D E M).source = 0 := (rfl)
@[simp] theorem target_targetIdempotent : (targetIdempotent D E M).target = 1 := (rfl)
@[simp] theorem arrow_targetIdempotent : (targetIdempotent D E M).arrow = 0 := (rfl)

variable (D E M) in
/-- The two diagonal idempotents are orthogonal and their sum is `1`. -/
theorem completeOrthogonalIdempotents :
    CompleteOrthogonalIdempotents ![sourceIdempotent D E M, targetIdempotent D E M] where
  idem i := by fin_cases i <;> ext <;> simp
  ortho i j h := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | (ext <;> simp)
  complete := by
    rw [Fin.sum_univ_two]
    ext <;> simp

/-- If the bimodule is zero, the triangular ring is the product of the two rings. -/
def equivProd [Subsingleton M] : TriangularRing D E M ≃+* D × E :=
  RingEquiv.ofRingHom (sourceHom.prod targetHom) diagonalHom
    (RingHom.ext fun _ ↦ rfl)
    (RingHom.ext fun _ ↦ TriangularRing.ext rfl rfl (Subsingleton.elim _ _))

@[simp]
theorem equivProd_apply [Subsingleton M] : equivProd t = (t.source, t.target) := (rfl)

@[simp]
theorem equivProd_symm_apply [Subsingleton M] (p : D × E) :
    (equivProd (M := M)).symm p = diagonalHom p := (rfl)

end Semiring

section Ring

variable [Ring D] [Ring E] [AddCommGroup M] [Module E M] [Module Dᵐᵒᵖ M] [SMulCommClass E Dᵐᵒᵖ M]

attribute [local instance] leftAction rightAction commuting

instance : Ring (TriangularRing D E M) := fast_instance% Equiv.ring coords

end Ring

end TriangularRing

end TauCeti
