/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompletedGroupAlgebra.Dual
public import TauCeti.RepresentationTheory.Smooth.TorsionAdmissible
import TauCeti.RepresentationTheory.Smooth.ProP
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.AdicCompletion.Sup
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Artinian.Module
import TauCeti.RingTheory.MatlisDuality.FiniteLength
import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.CosetBasis

/-!
# Torsion admissibility and the dual over the completed group algebra

Let `G` be a topological group, `A` a complete local ring with `A ⧸ (p)` Artinian, `E` an injective
envelope of the residue field of `A`, and `V` a smooth `p`-power torsion representation of
`G` over `A`. For a compact open subgroup `U` of `G`, the dual `Hom_A(V, E)` is a module over the
completed group algebra `A[[U]]` (`Representation.dualModuleOverCompletedGroupAlgebra`). If `U` has
an open pro-`p` subgroup, as every compact subgroup of a `p`-adic group does, then `V` is
torsion-admissible if and only if this dual is finitely generated over `A[[U]]`. For `A = 𝒪` the
integers of a finite extension `L` of `ℚ_p` and `E = L/𝒪`, the dual is the Pontryagin dual `V^∨`.

The implication from the dual to `V` uses no pro-`p` hypothesis and does not need `A` to be
complete. If `N` is an open normal subgroup of `U`, a finitely generated dual restricts to a
finitely generated `A`-module of functionals on `V^N[p]`, killed by `p`, hence of finite length;
Matlis duality gives the same length to `V^N[p]`, and this bounds the length of every `V^N[p^j]`.
For the converse, either `p` is a unit and `V = 0`, or `A` is complete along `(p)` and hence
Noetherian. In the second case let `P` be an open pro-`p` subgroup of `U`. The module `V^P[p]` is
Artinian, so it embeds in a finite power of `E`, and the coordinates of the embedding extend to
functionals on `V`. Every nonzero `P`-subrepresentation of `V` meets `V^P[p]` nontrivially, so no
nonzero vector is killed by all translates of these functionals, and they generate the dual by
`Representation.span_range_eq_top_iff_forall_eq_zero_of_forall_apply_eq_zero`.

In characteristic `p`, extending finitely many functionals from the invariants of a pro-`p` group
and detecting the kernel of the resulting map on those invariants is the method of Paškūnas's proof
that a smooth representation is admissible as soon as the invariants of one open pro-`p` subgroup
are finite-dimensional. That torsion admissibility can be tested on `V^P[p]` alone is proved without
duality, and over any commutative ring, in
`TauCeti/RepresentationTheory/Smooth/TorsionAdmissible/ProP.lean`.

## Main results

* `Representation.IsTorsionAdmissible.of_finite_dual_over_completedGroupAlgebra`: for `G` compact, a
  finitely generated dual forces torsion admissibility.
* `Representation.finite_dual_over_completedGroupAlgebra_of_isArtinian_invariants_inf_torsionBy`:
  for `G` compact pro-`p`, the dual is finitely generated as soon as `V^G[p]` is Artinian.
* `Representation.isTorsionAdmissible_iff_finite_dual_over_completedGroupAlgebra`: for `G` compact
  with an open pro-`p` subgroup, torsion admissibility is finite generation of the dual over
  `A[[G]]`.
* `OpenSubgroup.isTorsionAdmissible_iff_finite_dual_over_completedGroupAlgebra`: for any `G`
  and a compact open subgroup `U` of `G` with an open pro-`p` subgroup, torsion admissibility is
  finite generation of the dual over `A[[U]]`.

## References

* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique de la
  tour de Drinfeld*, Forum Math. Pi 11 (2023), e16, §1.1.2.
* M. Emerton, *Ordinary parts of admissible representations of p-adic reductive groups I.
  Definition and first properties*, Astérisque 331 (2010), 355–402, §2.2.
* V. Paškūnas, *Coefficient systems and supersingular representations of GL₂(F)*, Mém. Soc. Math.
  Fr. 99 (2004), Theorem 6.3.2.
-/

public section

open TauCeti Function

namespace Representation

universe u v

variable {A : Type u} [CommRing A] [IsLocalRing A] {G V : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module A V] {ρ : Representation A G V} {E : Type v} [AddCommGroup E]
  [Module A E] [Small.{v} A] {ι : IsLocalRing.ResidueField A →ₗ[A] E}

/-- **A finitely generated dual forces torsion admissibility.** Let `ρ` be a representation of a
compact group over a local ring `A`, in which every vector is fixed by an open normal subgroup, and
let `E` be an injective envelope of the residue field of `A`. If `Hom_A(V, E)` is finitely generated
over `A[[G]]`, then `ρ` is torsion-admissible with respect to every `a` with `A ⧸ (a)` Artinian. -/
theorem IsTorsionAdmissible.of_finite_dual_over_completedGroupAlgebra [SeparatelyContinuousMul G]
    [CompactSpace G] [HasOpenNormalInvariants ρ] (hι : IsInjectiveEnvelope ι) (a : A)
    [IsArtinianRing (A ⧸ Ideal.span {a})]
    (h : letI := ρ.dualModuleOverCompletedGroupAlgebra E
      Module.Finite (completedGroupAlgebra A G) (V →ₗ[A] E)) : IsTorsionAdmissible a ρ := by
  have := hι.moduleInjective
  refine .of_forall_openNormalSubgroup fun N ↦ ?_
  -- The dual of `V^N[a]` is finitely generated and killed by `a`, so it has finite length.
  let S := invariants (ρ.comp N.toSubgroup.subtype) ⊓ Submodule.torsionBy A V a
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have : Module.Finite A (S →ₗ[A] E) :=
    finite_linearMap_of_finite_dual_over_completedGroupAlgebra h N inf_le_left
  have hfin : IsFiniteLength A (S →ₗ[A] E) := by
    refine isFiniteLength_of_isTorsionBySet (I := Ideal.span {a}) ?_
    rw [Module.isTorsionBySet_span_singleton_iff]
    refine fun f ↦ LinearMap.ext fun v ↦ ?_
    have hv : a • v = 0 :=
      Subtype.ext ((Submodule.mem_torsionBy_iff _ _).1 (Submodule.mem_inf.1 v.property).2)
    rw [LinearMap.smul_apply, ← map_smul, hv, map_zero, LinearMap.zero_apply]
  rw [← Module.length_ne_top_iff, hι.length_linearMap] at hfin
  exact Module.length_ne_top_iff.1 hfin

variable {p : ℕ} [Fact p.Prime]

/-- If the `p`-torsion invariants of a smooth `p`-power torsion representation of a compact
pro-`p` group are Artinian, then finitely many functionals and their translates separate the
vectors. -/
private theorem exists_finite_family_with_separating_translates [SeparatelyContinuousMul G]
    [CompactSpace G] (hG : IsProP p G) [IsSmooth ρ] (hV : ∀ v : V, ∃ n : ℕ, (p : A) ^ n • v = 0)
    (hι : IsInjectiveEnvelope ι)
    (hart : IsArtinian A ↥(ρ.invariants ⊓ Submodule.torsionBy A V (p : A))) :
    ∃ (n : ℕ) (f : Fin n → V →ₗ[A] E), ∀ v : V, (∀ i γ, f i (ρ γ v) = 0) → v = 0 := by
  have := hι.moduleInjective
  let S := ρ.invariants ⊓ Submodule.torsionBy A V (p : A)
  obtain ⟨n, g, hg⟩ := IsArtinian.exists_injective_linearMap_pi (R := A) (M := S) (E := E)
    fun _ hm ↦ exists_apply_ne_zero_of_injective hι.injective hm
  choose f hf using fun i ↦ Module.Injective.extension_property A E S V S.subtype
    S.subtype_injective (LinearMap.proj i ∘ₗ g)
  refine ⟨n, f, fun v hv ↦
    eq_zero_of_forall_apply_eq_zero_of_isProP hG ρ hV f (fun w hw hpw h0 ↦ ?_) hv⟩
  let w' : S := ⟨w, hw, (Submodule.mem_torsionBy_iff _ _).2 hpw⟩
  refine congrArg Subtype.val (hg (a₁ := w') (a₂ := 0) (funext fun i ↦ ?_))
  have h1 : f i w = g w' i := LinearMap.congr_fun (hf i) w'
  rw [← h1, h0, map_zero, Pi.zero_apply]

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [ContinuousMul G]

/-- Let `A` be a complete Noetherian local ring, `E` an injective envelope of its residue field, and
`ρ` a smooth `p`-power torsion representation over `A` of a compact pro-`p` group `G`. If the
invariant vectors killed by `p` form an Artinian module, then the dual `Hom_A(V, E)` is finitely
generated over `A[[G]]`. -/
theorem finite_dual_over_completedGroupAlgebra_of_isArtinian_invariants_inf_torsionBy
    [IsNoetherianRing A] [CompactSpace G] (hG : IsProP p G) [IsSmooth ρ]
    (hV : ∀ v : V, ∃ n : ℕ, (p : A) ^ n • v = 0) (hι : IsInjectiveEnvelope ι)
    (hart : IsArtinian A ↥(ρ.invariants ⊓ Submodule.torsionBy A V (p : A))) :
    letI := ρ.dualModuleOverCompletedGroupAlgebra E
    Module.Finite (completedGroupAlgebra A G) (V →ₗ[A] E) := by
  let := ρ.dualModuleOverCompletedGroupAlgebra E
  obtain ⟨n, f, hf⟩ := exists_finite_family_with_separating_translates hG hV hι hart
  exact Module.finite_def.2 (Submodule.fg_def.2
    ⟨_, Set.finite_range f,
      (ρ.span_range_eq_top_iff_forall_eq_zero_of_forall_apply_eq_zero hι f).2 hf⟩)

variable [IsSmooth ρ] [IsArtinianRing (A ⧸ Ideal.span {(p : A)})]

/-- **Torsion admissibility is finite generation of the dual, for compact groups.** Let `G` be a
compact group with an open pro-`p` subgroup, `A` a complete local ring with `A ⧸ (p)` Artinian,
and `E` an injective envelope of the residue field of `A`. A smooth `p`-power torsion representation
`V` of `G` is torsion-admissible if and only if its dual `Hom_A(V, E)` is finitely generated over
`A[[G]]`. -/
theorem isTorsionAdmissible_iff_finite_dual_over_completedGroupAlgebra [CompactSpace G]
    (hG : ∃ P : OpenSubgroup G, IsProP p (P : Subgroup G))
    (hV : ∀ v : V, ∃ n : ℕ, (p : A) ^ n • v = 0) (hι : IsInjectiveEnvelope ι) :
    IsTorsionAdmissible (p : A) ρ ↔
      letI := ρ.dualModuleOverCompletedGroupAlgebra E
      Module.Finite (completedGroupAlgebra A G) (V →ₗ[A] E) := by
  refine ⟨fun h ↦ ?_, .of_finite_dual_over_completedGroupAlgebra hι _⟩
  obtain ⟨P, hP⟩ := hG
  let := ρ.dualModuleOverCompletedGroupAlgebra E
  by_cases hp : IsUnit (p : A)
  · -- If `p` is a unit, then `V = 0`.
    have : Subsingleton V := subsingleton_of_forall_eq 0 fun v ↦
      let ⟨n, hn⟩ := hV v
      (hp.pow n).smul_eq_zero.1 hn
    infer_instance
  -- Otherwise `A` is complete along `(p)` with Artinian quotient, so it is Noetherian.
  have hfg : (Ideal.span {(p : A)}).FG := Submodule.fg_span_singleton _
  have := IsAdicComplete.of_fg_le (M := A) hfg
    (IsLocalRing.le_maximalIdeal (mt Ideal.span_singleton_eq_top.1 hp))
  have : IsNoetherianRing A := Ideal.isNoetherianRing_of_isAdicComplete _ hfg
  have := (P : Subgroup G).toSubmonoid.continuousMul
  let := dualModuleOverCompletedGroupAlgebra (ρ.comp (P : Subgroup G).subtype) E
  have hart : IsFiniteLength A ↥(invariants (ρ.comp (P : Subgroup G).subtype) ⊓
      Submodule.torsionBy A V (p : A)) := by
    have h1 := h.isFiniteLength P P.isClosed.isCompact 1
    rwa [pow_one] at h1
  exact (completedGroupAlgebra.finite_iff_finite A P.isOpen _
    (ρ.dualModuleOverCompletedGroupAlgebra_comp_smul _ _)).1 <|
      finite_dual_over_completedGroupAlgebra_of_isArtinian_invariants_inf_torsionBy hP hV hι
        (isFiniteLength_iff_isNoetherian_isArtinian.1 hart).2

/-- **Torsion admissibility is finite generation of the dual.** Let `U` be any compact open
subgroup of `G` that has an open pro-`p` subgroup, `A` a complete local ring with `A ⧸ (p)`
Artinian, and `E` an injective envelope of the residue field of `A`. A smooth `p`-power torsion
representation `V` of `G` is torsion-admissible if and only if its dual `Hom_A(V, E)` is
finitely generated over `A[[U]]`. In particular the latter condition does not depend on `U`. -/
theorem _root_.OpenSubgroup.isTorsionAdmissible_iff_finite_dual_over_completedGroupAlgebra
    (U : OpenSubgroup G) [CompactSpace (U : Subgroup G)]
    (hU : ∃ P : OpenSubgroup (U : Subgroup G), IsProP p (P : Subgroup U))
    (hV : ∀ v : V, ∃ n : ℕ, (p : A) ^ n • v = 0) (hι : IsInjectiveEnvelope ι) :
    IsTorsionAdmissible (p : A) ρ ↔
      letI := dualModuleOverCompletedGroupAlgebra (ρ.comp (U : Subgroup G).subtype) E
      Module.Finite (completedGroupAlgebra A (U : Subgroup G)) (V →ₗ[A] E) :=
  have := (U : Subgroup G).toSubmonoid.continuousMul
  U.isTorsionAdmissible_comp_iff.symm.trans
    (Representation.isTorsionAdmissible_iff_finite_dual_over_completedGroupAlgebra hU hV hι)

end Representation
