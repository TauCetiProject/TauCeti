/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.RepresentationTheory.Stabilizer
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.OpenSubgroup
public import TauCeti.RepresentationTheory.GaloisLattice.Basic
import TauCeti.RepresentationTheory.Smooth.Basic

/-!
# Finite quotients acting on Galois lattices

A finite module representation whose vectors have open stabilizers has open kernel
(`Representation.IsSmooth.isOpen_ker`). The Krull neighborhood basis then puts a finite-dimensional
normal subextension's fixing subgroup inside that kernel, so the quotient of the Galois group by the
kernel is finite. The original action therefore factors faithfully through a finite group.

This finite-quotient reduction is the first descent step in the classification of non-split tori:
the Galois action on a torus character lattice factors through a finite Galois quotient, after
which the corresponding split torus can be descended from a finite extension.

## Main declarations

* `TauCeti.galoisLatticeProperty_iff_isOpen_ker`: a finite free integral representation is a Galois
  lattice exactly when its kernel is open.
* `TauCeti.GaloisLatticeCat.actionQuotient`: the finite quotient of the absolute Galois group
  acting faithfully on a Galois lattice.
* `TauCeti.GaloisLatticeCat.actionQuotientRepresentation`: the induced representation of that
  finite quotient.

## References

See J. S. Milne, *Algebraic Groups* (2017), Theorem 12.23 and Corollary 12.24.
-/

public section

namespace TauCeti.GaloisLatticeCat

universe u

variable {k : Type u} [Field k]

/-- The module structure stored in the bundled representation. -/
noncomputable local instance storedModule (M : GaloisLatticeCat k) : Module ℤ M.obj :=
  M.obj.hV2

/-- The kernel of the absolute-Galois representation on a Galois lattice is open. -/
theorem isOpen_ker_ρ (M : GaloisLatticeCat k) :
    IsOpen (M.obj.ρ.ker : Set (Field.absoluteGaloisGroup k)) := by
  have hM := (galoisLatticeProperty_iff k M.obj).mp M.property
  let _ : Module.Free ℤ M.obj := hM.1.1
  let _ : Module.Finite ℤ M.obj := hM.1.2
  have : M.obj.ρ.IsSmooth := (Representation.isSmooth_iff _).2 fun x ↦ by
    simpa only [Representation.coe_stabilizer] using hM.2 x
  exact Representation.IsSmooth.isOpen_ker

/-- The finite quotient of the absolute Galois group that acts faithfully on a Galois lattice. -/
abbrev actionQuotient (M : GaloisLatticeCat k) :=
  Field.absoluteGaloisGroup k ⧸ M.obj.ρ.ker

/-- The quotient of the absolute Galois group acting on a Galois lattice is finite. -/
noncomputable instance instFiniteActionQuotient (M : GaloisLatticeCat k) :
    Finite (actionQuotient M) :=
  Field.absoluteGaloisGroup.finite_quotient_of_isOpen M.obj.ρ.ker (isOpen_ker_ρ M)

/-- The representation of the finite action quotient induced by a Galois lattice. It is
faithful by construction, since the quotient is by the kernel of the original action. -/
noncomputable def actionQuotientRepresentation (M : GaloisLatticeCat k) :
    Representation ℤ (actionQuotient M) M.obj :=
  QuotientGroup.lift M.obj.ρ.ker M.obj.ρ le_rfl

/-- The quotient representation acts on a coset through any representative. -/
@[simp]
theorem actionQuotientRepresentation_mk_apply (M : GaloisLatticeCat k)
    (sigma : Field.absoluteGaloisGroup k) (x : M.obj) :
    actionQuotientRepresentation M (sigma : actionQuotient M) x =
      M.obj.ρ sigma x := by
  simp [actionQuotientRepresentation]

/-- The action of a Galois lattice is the pullback of its finite-quotient representation. -/
theorem actionQuotientRepresentation_comp_mk (M : GaloisLatticeCat k) :
    (actionQuotientRepresentation M).comp (QuotientGroup.mk' M.obj.ρ.ker) = M.obj.ρ := by
  simp [actionQuotientRepresentation]

/-- The representation of the finite action quotient is faithful. -/
theorem actionQuotientRepresentation_injective (M : GaloisLatticeCat k) :
    Function.Injective (actionQuotientRepresentation M) := by
  exact (QuotientGroup.injective_lift_iff M.obj.ρ.ker M.obj.ρ le_rfl).2 rfl

end TauCeti.GaloisLatticeCat

namespace TauCeti

universe u

/-- An integral representation of the absolute Galois group is a Galois lattice exactly when its
module is finite free and its kernel is open. -/
theorem galoisLatticeProperty_iff_isOpen_ker (k : Type u) [Field k]
    (M : Rep.{u} ℤ (Field.absoluteGaloisGroup k)) :
    galoisLatticeProperty k M ↔
      (@Module.Free ℤ M _ _ M.hV2 ∧ @Module.Finite ℤ M _ _ M.hV2) ∧
        IsOpen (M.ρ.ker : Set (Field.absoluteGaloisGroup k)) := by
  rw [galoisLatticeProperty_iff]
  refine and_congr_right fun h ↦
    ⟨fun hM ↦ GaloisLatticeCat.isOpen_ker_ρ ⟨M, (galoisLatticeProperty_iff k M).2 ⟨h, hM⟩⟩,
      fun hM x ↦ ?_⟩
  exact Subgroup.isOpen_mono (H₂ := M.ρ.stabilizer x) (fun σ hσ ↦
    Representation.mem_stabilizer.2 (by rw [MonoidHom.mem_ker.1 hσ, one_apply_eq_self])) hM

end TauCeti
