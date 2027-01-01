/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.TorsionAdmissible
import TauCeti.RepresentationTheory.PGroupInvariants.FiniteLength
import TauCeti.RingTheory.Length.Kernel
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Testing torsion admissibility on one pro-`p` subgroup

Let `ρ` be a representation of a topological group `G` on a module `V` over a commutative ring `A`,
and let `P` be a compact open pro-`p` subgroup of `G`. Torsion admissibility asks that `V^U[p^j]`
have finite length for every compact open subgroup `U` and every `j`. This file shows that the
single module `V^P[p]` decides it. No condition on `A` is needed, and `ρ` is neither assumed to be
smooth nor to be `p`-power torsion.

It is enough to treat the open normal subgroups `N` of `P`. The finite `p`-group `P ⧸ N` acts on
`V^N[p]` with invariants `V^P[p]`, so `V^N[p]` has finite length by
`Representation.isFiniteLength_of_isPGroup`. Multiplication by `p` on `V^N` has kernel `V^N[p]`, so
the kernels `V^N[p^j]` of its iterates have finite length too.

Over a field of characteristic `p` this is the theorem of Paškūnas that a smooth representation is
admissible as soon as the invariants of one open pro-`p` subgroup are finite-dimensional. His proof
embeds the representation in a finite sum of copies of an injective envelope instead.

## Main results

* `Representation.isTorsionAdmissible_iff_isFiniteLength_invariants_inf_torsionBy`: a representation
  is torsion-admissible with respect to `p` if and only if `V^P[p]` has finite length.

## References

* V. Paškūnas, *Coefficient systems and supersingular representations of GL₂(F)*, Mém. Soc. Math.
  Fr. 99 (2004), Theorem 6.3.2.
-/

public section

open TauCeti

namespace Representation

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module A V] {p : ℕ} [Fact p.Prime]

/-- For an open normal subgroup `N` of a compact pro-`p` group `G`, the vectors fixed by `N` and
killed by `p` have finite length as soon as those fixed by `G` and killed by `p` do. -/
private theorem isFiniteLength_invariants_inf_torsionBy_of_isProP [CompactSpace G]
    (hG : IsProP p G) (ρ : Representation A G V)
    (h : IsFiniteLength A ↥(ρ.invariants ⊓ Submodule.torsionBy A V (p : A)))
    (N : OpenNormalSubgroup G) :
    IsFiniteLength A ↥(invariants (ρ.comp N.toSubgroup.subtype) ⊓
      Submodule.torsionBy A V (p : A)) := by
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  let τ := ρ.quotientToInvariants N.toSubgroup
  -- The vectors killed by `p` form a subrepresentation of `V^N`.
  let T : Subrepresentation τ :=
    ⟨Submodule.torsionBy A _ (p : A), fun g v hv ↦ by
      rw [Submodule.mem_torsionBy_iff] at hv ⊢
      rw [← map_smul, hv, map_zero]⟩
  have hT (v : T.toSubmodule) :
      (p : A) • ((v : invariants (ρ.comp N.toSubgroup.subtype)) : V) = 0 :=
    congrArg Subtype.val ((Submodule.mem_torsionBy_iff _ _).1 v.property)
  have hinv : IsFiniteLength A T.toRepresentation.invariants := by
    refine h.of_injective (f := ((invariants (ρ.comp N.toSubgroup.subtype)).subtype ∘ₗ
      T.toSubmodule.subtype ∘ₗ T.toRepresentation.invariants.subtype).codRestrict _ fun v ↦
        Submodule.mem_inf.2 ⟨fun g ↦ ?_, (Submodule.mem_torsionBy_iff _ _).2 (hT v)⟩) ?_
    · exact congrArg (fun w : T.toSubmodule ↦ ((w : invariants (ρ.comp N.toSubgroup.subtype)) : V))
        (v.property (g : G ⧸ N.toSubgroup))
    · exact fun v w hvw ↦ Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun u : ↥(ρ.invariants ⊓
        Submodule.torsionBy A V (p : A)) ↦ (u : V)) hvw)))
  have hfin := isFiniteLength_of_isPGroup (isProP_iff.1 hG N) T.toRepresentation (fun v ↦ by
    rw [← Nat.cast_smul_eq_nsmul A]; exact Subtype.ext (Subtype.ext (hT v))) hinv
  exact hfin.of_injective (f := LinearMap.codRestrict T.toSubmodule
    (Submodule.inclusion inf_le_left) fun v ↦ (Submodule.mem_torsionBy_iff _ _).2
      (Subtype.ext ((Submodule.mem_torsionBy_iff _ _).1 (Submodule.mem_inf.1 v.property).2)))
    fun v w hvw ↦ Subtype.ext (congrArg (fun u : T.toSubmodule ↦
      ((u : invariants (ρ.comp N.toSubgroup.subtype)) : V)) hvw)

/-- If the vectors of a submodule `S` killed by `a` have finite length, then so do those killed by
`a ^ j`. -/
private theorem isFiniteLength_inf_torsionBy_pow {S : Submodule A V} {a : A}
    (h : IsFiniteLength A ↥(S ⊓ Submodule.torsionBy A V a)) (j : ℕ) :
    IsFiniteLength A ↥(S ⊓ Submodule.torsionBy A V (a ^ j)) := by
  let m : Module.End A S := algebraMap A _ a
  have hpow (v : S) : (m ^ j) v = a ^ j • v := by
    rw [← map_pow, Module.algebraMap_end_apply]
  have hker : IsFiniteLength A (LinearMap.ker m) :=
    h.of_injective (f := (S.subtype ∘ₗ (LinearMap.ker m).subtype).codRestrict _ fun v ↦
      Submodule.mem_inf.2 ⟨v.val.property, (Submodule.mem_torsionBy_iff _ _).2
        (congrArg Subtype.val (LinearMap.mem_ker.1 v.property))⟩)
      fun v w hvw ↦ Subtype.ext (Subtype.ext (congrArg
        (fun u : ↥(S ⊓ Submodule.torsionBy A V a) ↦ (u : V)) hvw))
  have hkerj : IsFiniteLength A (LinearMap.ker (m ^ j)) :=
    Module.length_ne_top_iff.1 (ne_top_of_le_ne_top
      (WithTop.mul_ne_top (ENat.natCast_ne_top _) (Module.length_ne_top_iff.2 hker))
      (Module.End.length_ker_pow_le m j))
  exact hkerj.of_injective (f := (Submodule.inclusion inf_le_left).codRestrict _ fun v ↦
      LinearMap.mem_ker.2 ((hpow _).trans (Subtype.ext
        ((Submodule.mem_torsionBy_iff _ _).1 (Submodule.mem_inf.1 v.property).2))))
    fun v w hvw ↦ Subtype.ext (congrArg (fun u : LinearMap.ker (m ^ j) ↦ ((u : S) : V)) hvw)

/-- **Torsion admissibility can be tested on one pro-`p` subgroup.** Let `P` be a compact open
pro-`p` subgroup of a topological group `G`, and `ρ` any representation of `G` on a module `V` over
any commutative ring. Then `ρ` is torsion-admissible with respect to `p` if and only if the vectors
fixed by `P` and killed by `p` form a module of finite length: neither smaller subgroups nor higher
powers of `p` need to be considered. -/
theorem isTorsionAdmissible_iff_isFiniteLength_invariants_inf_torsionBy {ρ : Representation A G V}
    (P : OpenSubgroup G) [CompactSpace (P : Subgroup G)] (hP : IsProP p (P : Subgroup G)) :
    IsTorsionAdmissible (p : A) ρ ↔ IsFiniteLength A
      ↥(invariants (ρ.comp (P : Subgroup G).subtype) ⊓ Submodule.torsionBy A V (p : A)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h.isFiniteLength P (isCompact_iff_compactSpace.2 ‹_›) 1
    rwa [pow_one] at h1
  have := (P : Subgroup G).toSubmonoid.separatelyContinuousMul
  refine (isTorsionAdmissible_comp_openSubgroup_iff P).1 <|
    .of_forall_le (p := fun _ : OpenNormalSubgroup (P : Subgroup G) ↦ True)
      (U := fun N ↦ N.toSubgroup) (fun K _ ↦ ?_) fun N _ j ↦ isFiniteLength_inf_torsionBy_pow
        (isFiniteLength_invariants_inf_torsionBy_of_isProP hP _ h N) j
  have := K.toSubgroup.quotient_finite_of_isOpen K.isOpen
  have : K.toSubgroup.FiniteIndex := K.toSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨N, hN, -⟩ := K.exists_openNormalSubgroup_le
  exact ⟨N, True.intro, hN⟩

end Representation
