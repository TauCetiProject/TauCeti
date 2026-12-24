/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.FieldTheory.Galois.FixedField
public import TauCeti.RepresentationTheory.GaloisLattice.Basic

/-!
# Finite quotients acting on Galois lattices

A finite module representation whose vectors have open stabilizers has open kernel. Indeed, the
kernel is already the intersection of the stabilizers of a finite generating family. The Krull
neighborhood basis then puts a finite-dimensional normal subextension's fixing subgroup inside
that kernel, so the quotient of the Galois group by the kernel is finite. The original action
therefore factors faithfully through a finite group.

This finite-quotient reduction is the first descent step in the classification of non-split tori:
the Galois action on a torus character lattice factors through a finite Galois quotient, after
which the corresponding split torus can be descended from a finite extension.

## Main declarations

* `Representation.isOpen_ker_of_finite`: open point stabilizers imply an open kernel on a finite
  module.
* `Field.absoluteGaloisGroup.exists_finiteDimensional_normal_fixingSubgroup_le`: every open
  subgroup of a Galois group contains the fixing subgroup of a finite-dimensional normal
  subextension.
* `Field.absoluteGaloisGroup.finiteIndex_of_isOpen`: open subgroups of any subgroup of a Galois
  group have finite index.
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

namespace Representation

universe u v w

variable {R : Type u} [Semiring R]
variable {G : Type v} [Group G] [TopologicalSpace G]
variable {V : Type w} [AddCommMonoid V] [Module R V] [Module.Finite R V]

/-- A representation on a finite module has open kernel if every vector stabilizer is open.

It is enough to intersect the stabilizers of a finite generating family: an element fixes those
generators exactly when its linear action is the identity. -/
theorem isOpen_ker_of_finite (rho : Representation R G V)
    (hopen : ∀ x : V, IsOpen {g | rho g x = x}) :
    IsOpen (rho.ker : Set G) := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := V)
  let _ : MulAction G V := {
    smul g x := rho g x
    one_smul x := by
      -- Expose the local action, whose scalar operation is definitionally `rho`.
      change rho 1 x = x
      rw [map_one, one_apply_eq_self]
    mul_smul g h x := by
      -- Expose the local action, whose scalar operation is definitionally `rho`.
      change rho (g * h) x = rho g (rho h x)
      rw [map_mul, mul_apply_eq_comp]
  }
  let U : Subgroup G :=
    ⨅ i : Fin n, MulAction.stabilizer G (s i)
  have hU : U = rho.ker := by
    apply le_antisymm
    · intro g hg
      rw [MonoidHom.mem_ker]
      apply LinearMap.ext_on_range hs
      intro i
      exact MulAction.mem_stabilizer_iff.mp (Subgroup.mem_iInf.mp hg i)
    · intro g hg
      rw [Subgroup.mem_iInf]
      intro i
      rw [MulAction.mem_stabilizer_iff]
      -- The stabilizer uses the local action; expose its defining representation.
      change rho g (s i) = s i
      rw [MonoidHom.mem_ker.mp hg, one_apply_eq_self]
  rw [← hU, Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite fun i ↦ hopen (s i)

end Representation

namespace Field.absoluteGaloisGroup

universe u v

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [Normal K L]

/-- Every open subgroup of the Galois group of a normal extension contains the fixing subgroup of
a finite-dimensional normal intermediate extension. -/
theorem exists_finiteDimensional_normal_fixingSubgroup_le
    (U : Subgroup Gal(L/K)) (hU : IsOpen (U : Set Gal(L/K))) :
    ∃ E : IntermediateField K L,
      FiniteDimensional K E ∧ Normal K E ∧ E.fixingSubgroup ≤ U := by
  have hU_nhds := hU.mem_nhds U.one_mem
  rw [_root_.krullTopology_mem_nhds_one_iff_of_normal K L] at hU_nhds
  exact hU_nhds

omit [Normal K L] in
/-- Every open subgroup of the automorphism group of an extension has finite quotient. -/
theorem finite_quotient_of_isOpen
    (U : Subgroup Gal(L/K)) (hU : IsOpen (U : Set Gal(L/K))) :
    Finite (Gal(L/K) ⧸ U) := by
  obtain ⟨E, hEfinite, hEU⟩ :=
    (_root_.krullTopology_mem_nhds_one_iff K L (U : Set Gal(L/K))).mp (hU.mem_nhds U.one_mem)
  have : U.FiniteIndex := Subgroup.finiteIndex_of_le hEU
  exact Subgroup.finite_quotient_of_finiteIndex (H := U)

omit [Normal K L] in
/-- In every subgroup `J` of the automorphism group of an extension, closed or not, the open
subgroups have finite index. -/
theorem finiteIndex_of_isOpen {J : Subgroup Gal(L/K)} (U : Subgroup J)
    (hU : IsOpen (U : Set J)) : U.FiniteIndex := by
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype _ _ _).1 (hU.mem_nhds U.one_mem)
  obtain ⟨E, hE, hEV⟩ := (_root_.krullTopology_mem_nhds_one_iff K L V).1 hV
  exact Subgroup.finiteIndex_of_le (H := E.fixingSubgroup.subgroupOf J) fun σ hσ ↦ hVU (hEV hσ)

end Field.absoluteGaloisGroup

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
  exact Representation.isOpen_ker_of_finite M.obj.ρ hM.2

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
  let _ : MulAction (Field.absoluteGaloisGroup k) M := .compHom M M.ρ
  exact Subgroup.isOpen_mono (H₂ := MulAction.stabilizer (Field.absoluteGaloisGroup k) x)
    (fun σ hσ ↦ by rw [MulAction.mem_stabilizer_iff, MulAction.compHom_smul_def,
      MonoidHom.mem_ker.1 hσ, one_smul]) hM

end TauCeti
