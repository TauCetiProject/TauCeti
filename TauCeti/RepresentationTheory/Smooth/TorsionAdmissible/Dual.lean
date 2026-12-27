/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompletedGroupAlgebra.Dual
public import TauCeti.RepresentationTheory.Smooth.TorsionAdmissible
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
import TauCeti.Algebra.Module.Injective.Cogenerator.LocalRing
import TauCeti.Algebra.Module.Injective.Envelope.Existence
import TauCeti.RepresentationTheory.Smooth.ProP
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Artinian.Module
import TauCeti.RingTheory.Artinian.Quotient
import TauCeti.RingTheory.MatlisDuality.FiniteLength
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.CosetBasis

/-!
# Torsion admissibility and the dual over the completed group algebra

Let `G` be a topological group, `A` a complete Noetherian local ring with `A ⧸ (p)` Artinian, `E` an
injective envelope of the residue field of `A`, and `V` a smooth `p`-power torsion representation of
`G` over `A`. For a compact open subgroup `U` of `G`, the dual `Hom_A(V, E)` is a module over the
completed group algebra `A[[U]]` (`Representation.completedDualModule`). If `U` has an open pro-`p`
subgroup, as every compact subgroup of a `p`-adic group does, then `V` is torsion-admissible if and
only if this dual is finitely generated over `A[[U]]`. For `A = 𝒪` the integers of a finite
extension `L` of `ℚ_p` and `E = L/𝒪`, the dual is the Pontryagin dual `V^∨`.

The implication from the dual to `V` uses no pro-`p` hypothesis and does not need `A` to be
complete. If `N` is an open normal subgroup of `U`, a finitely generated dual restricts to a
finitely generated `A`-module of functionals on `V^N[p^j]`, killed by `p^j`, hence of finite length;
Matlis duality gives the same length to `V^N[p^j]`. For the converse, let `P` be an open pro-`p`
subgroup of `U`. The module `V^P[p]` is Artinian, so it embeds in a finite power of `E`, and the
coordinates of the embedding extend to functionals on `V`. Every nonzero `P`-subrepresentation of
`V` meets `V^P[p]` nontrivially, so no nonzero vector is killed by all translates of these
functionals, and they generate the dual by `Representation.span_range_eq_top_iff_forall_eq_zero`.

This argument only uses `V^P[p]`, so torsion admissibility can be tested on that one module. Since
the dual of a quotient of `V` is a submodule of the dual of `V`, it also shows that torsion
admissibility passes to quotients when `A[[U]]` is left Noetherian. That property of `A[[U]]`, which
holds for compact `p`-adic Lie groups by a theorem of Lazard, is a hypothesis here.

## Main results

* `Representation.IsTorsionAdmissible.of_finite_dual`: for `G` compact, a finitely generated dual
  forces torsion admissibility.
* `Representation.finite_completedDual_of_isArtinian`: for `G` compact pro-`p`, the dual is
  finitely generated as soon as `V^G[p]` is Artinian.
* `Representation.isTorsionAdmissible_iff_finite_completedDual`,
  `Representation.isTorsionAdmissible_iff_finite_completedDual_comp`: torsion admissibility is
  finite generation of the dual over `A[[G]]` for `G` compact, and over `A[[U]]` for `U` compact
  open in general.
* `Representation.isTorsionAdmissible_iff_isFiniteLength_of_isProP`: torsion admissibility means
  that `V^P[p]` has finite length, for one compact open pro-`p` subgroup `P`.
* `Representation.IsTorsionAdmissible.of_surjective`: quotients of torsion-admissible
  representations are torsion-admissible when `A[[U]]` is left Noetherian.

## References

* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique de la
  tour de Drinfeld*, Forum Math. Pi 11 (2023), e16, §1.1.2.
* M. Emerton, *Ordinary parts of admissible representations of p-adic reductive groups I.
  Definition and first properties*, Astérisque 331 (2010), 355–402, §2.2.
-/

public section

open TauCeti Function

namespace Representation

universe u v

variable {A : Type u} [CommRing A] {G V W : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
  {ρ : Representation A G V} {σ : Representation A G W}

/-- A family of functionals separating the `p`-torsion invariants of a smooth `p`-power torsion
representation of a compact pro-`p` group separates all vectors, once translates are allowed. -/
private theorem eq_zero_of_forall_apply_eq_zero [IsTopologicalGroup G] [CompactSpace G]
    {p : ℕ} [Fact p.Prime] {E : Type*} [AddCommGroup E] [Module A E] (hG : IsProP p G)
    [IsSmooth ρ] (hV : ∀ v : V, ∃ n : ℕ, (p : A) ^ n • v = 0) {I : Type*}
    (f : I → V →ₗ[A] E)
    (hf : ∀ v ∈ ρ.invariants, (p : A) • v = 0 → (∀ i, f i v = 0) → v = 0) {v : V}
    (hv : ∀ i γ, f i (ρ γ v) = 0) : v = 0 := by
  by_contra hv0
  -- Some multiple `u = p ^ n • v` is nonzero and killed by `p`.
  classical
  have hex := hV v
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 ↦
    hv0 (by simpa [h0] using Nat.find_spec hex)
  have hu0 : (p : A) ^ n • v ≠ 0 := Nat.find_min hex (hn ▸ n.lt_succ_self)
  have hpu : (p : A) • (p : A) ^ n • v = 0 := by
    rw [smul_smul, ← pow_succ', ← hn]
    exact Nat.find_spec hex
  obtain ⟨w, hwu, hw, hw0⟩ :=
    exists_ne_zero_mem_cyclicSubrepresentation_mem_invariants_of_isProP hG ρ hu0
      (by rwa [← Nat.cast_smul_eq_nsmul A])
  refine hw0 (hf w hw ?_ fun i ↦ ?_)
  · exact (Submodule.mem_torsionBy_iff _ _).1 (mem_of_mem_cyclicSubrepresentation (fun γ ↦
      (Submodule.mem_torsionBy_iff _ _).2 (by rw [← map_smul, hpu, map_zero])) hwu)
  · exact LinearMap.mem_ker.1 (mem_of_mem_cyclicSubrepresentation (p := LinearMap.ker (f i))
      (fun γ ↦ LinearMap.mem_ker.2 (by rw [map_smul, map_smul, hv, smul_zero])) hwu)

variable {E : Type v} [AddCommGroup E] [Module A E] [Small.{v} A]

/-- Let `S` be a submodule of the vectors fixed by an open normal subgroup. If the dual of `V` is
finitely generated over `A[[G]]`, then the dual of `S` is finitely generated over `A`. -/
private theorem finite_linearMap_of_finite_dual [HasOpenNormalInvariants ρ]
    [Module.Injective A E] (h : letI := ρ.completedDualModule E
      Module.Finite (completedGroupAlgebra A G) (V →ₗ[A] E))
    (N : OpenNormalSubgroup G) [Finite (G ⧸ N.toSubgroup)] {S : Submodule A V}
    (hS : S ≤ invariants (ρ.comp N.toSubgroup.subtype)) : Module.Finite A (S →ₗ[A] E) := by
  let := ρ.completedDualModule E
  have := ρ.isScalarTower_completedDualModule E
  obtain ⟨s, hs⟩ := h.fg_top
  -- The functionals `f ∘ ρ γ⁻¹` on `S`, for `f` in `s` and `γ` a representative of `G ⧸ N`.
  let r : (V →ₗ[A] E) →ₗ[A] S →ₗ[A] E := S.subtype.lcomp A E
  let t (i : s × G ⧸ N.toSubgroup) : S →ₗ[A] E :=
    r (completedGroupAlgebra.of A G i.2.out • i.1.val)
  -- On `S`, an element of `A[[G]]` acts on functionals through its projection to `A[G ⧸ N]`.
  have hr (x y : completedGroupAlgebra A G)
      (hxy : completedGroupAlgebra.proj A G N x = completedGroupAlgebra.proj A G N y)
      (f : V →ₗ[A] E) : r (x • f) = r (y • f) := LinearMap.ext fun v ↦ by
    have hv := ρ.completedSMul_eq_zero_of_proj_eq_zero (N := N)
      (x := (completedGroupAlgebra.antipode A G (x - y)).unop)
      (by rw [completedGroupAlgebra.proj_unop_antipode, map_sub, hxy, sub_self, map_zero])
      (hS v.property)
    rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, ← sub_smul]
    exact (completedDualModule_smul_apply ρ (x - y) f v).trans (by rw [hv, map_zero])
  have hmem (f : V →ₗ[A] E) (x : completedGroupAlgebra A G) :
      r (x • f) ∈ Submodule.span A (Set.range t) := by
    have hf : f ∈ Submodule.span (completedGroupAlgebra A G) (s : Set (V →ₗ[A] E)) :=
      hs ▸ Submodule.mem_top
    induction hf using Submodule.span_induction generalizing x with
    | mem f hf =>
      obtain ⟨y, hy, hyx⟩ := completedGroupAlgebra.exists_mem_span_range_of_proj_eq A G x N
      rw [hr x y hyx.symm]
      clear hyx
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨γ, rfl⟩ := hz
        refine Submodule.subset_span ⟨(⟨f, hf⟩, γ), hr _ _ ?_ f⟩
        rw [completedGroupAlgebra.proj_of, completedGroupAlgebra.proj_of, QuotientGroup.out_eq']
      | zero => simp
      | add y z _ _ hy hz => rw [add_smul, map_add]; exact add_mem hy hz
      | smul c y _ hy => rw [smul_assoc, map_smul]; exact Submodule.smul_mem _ _ hy
    | zero => simp
    | add f g _ _ hf hg => rw [smul_add, map_add]; exact add_mem (hf x) (hg x)
    | smul y f _ hf => rw [smul_smul]; exact hf _
  -- Every functional on `S` extends to `V`, so these finitely many functionals span.
  refine Module.finite_def.2 (Submodule.fg_def.2 ⟨_, Set.finite_range t, eq_top_iff.2 fun g _ ↦ ?_⟩)
  obtain ⟨f, rfl⟩ := Module.Injective.extension_property A E S V S.subtype S.subtype_injective g
  have hf := hmem f 1
  rwa [one_smul] at hf

variable [IsLocalRing A] {ι : IsLocalRing.ResidueField A →ₗ[A] E} {p : ℕ} [Fact p.Prime]

/-- If the `p`-torsion invariants of a smooth `p`-power torsion representation of a compact
pro-`p` group are Artinian, then finitely many functionals and their translates separate the
vectors. -/
private theorem exists_forall_apply_eq_zero [IsTopologicalGroup G] [CompactSpace G]
    (hG : IsProP p G) [IsSmooth ρ] (hV : ∀ v : V, ∃ n : ℕ, (p : A) ^ n • v = 0)
    (hι : IsInjectiveEnvelope ι)
    (hart : IsArtinian A ↥(ρ.invariants ⊓ Submodule.torsionBy A V (p : A))) :
    ∃ (n : ℕ) (f : Fin n → V →ₗ[A] E), ∀ v : V, (∀ i γ, f i (ρ γ v) = 0) → v = 0 := by
  have := hι.moduleInjective
  let S := ρ.invariants ⊓ Submodule.torsionBy A V (p : A)
  obtain ⟨n, g, hg⟩ := IsArtinian.exists_injective_linearMap_pi (R := A) (M := S) (E := E)
    fun _ hm ↦ exists_apply_ne_zero_of_injective hι.injective hm
  choose f hf using fun i ↦ Module.Injective.extension_property A E S V S.subtype
    S.subtype_injective (LinearMap.proj i ∘ₗ g)
  refine ⟨n, f, fun v hv ↦ eq_zero_of_forall_apply_eq_zero hG hV f (fun w hw hpw h0 ↦ ?_) hv⟩
  let w' : S := ⟨w, hw, (Submodule.mem_torsionBy_iff _ _).2 hpw⟩
  refine congrArg Subtype.val (hg (a₁ := w') (a₂ := 0) (funext fun i ↦ ?_))
  have h1 : f i w = g w' i := LinearMap.congr_fun (hf i) w'
  rw [← h1, h0, map_zero, Pi.zero_apply]

variable [IsNoetherianRing A] [IsTopologicalGroup G]

/-- **A finitely generated dual forces torsion admissibility.** Let `ρ` be a representation of a
compact group over a Noetherian local ring `A`, in which every vector is fixed by an open normal
subgroup, and let `E` be an injective envelope of the residue field of `A`. If `Hom_A(V, E)` is
finitely generated over `A[[G]]`, then `ρ` is torsion-admissible with respect to every `a` with
`A ⧸ (a)` Artinian. -/
theorem IsTorsionAdmissible.of_finite_dual [CompactSpace G] [HasOpenNormalInvariants ρ]
    (hι : IsInjectiveEnvelope ι) (a : A) [IsArtinianRing (A ⧸ Ideal.span {a})]
    (h : letI := ρ.completedDualModule E
      Module.Finite (completedGroupAlgebra A G) (V →ₗ[A] E)) : IsTorsionAdmissible a ρ := by
  have := hι.moduleInjective
  refine .of_forall_le (p := fun _ : OpenNormalSubgroup G ↦ True) (U := fun N ↦ N.toSubgroup)
    (fun K _ ↦ ?_) fun N _ j ↦ ?_
  · have := K.toSubgroup.quotient_finite_of_isOpen K.isOpen
    have : K.toSubgroup.FiniteIndex := K.toSubgroup.finiteIndex_of_finite_quotient
    obtain ⟨N, hN, -⟩ := K.exists_openNormalSubgroup_le
    exact ⟨N, True.intro, hN⟩
  -- The dual of `V^N[a^j]` is finitely generated and killed by `a^j`, so it has finite length.
  let S := invariants (ρ.comp N.toSubgroup.subtype) ⊓ Submodule.torsionBy A V (a ^ j)
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have : Module.Finite A (S →ₗ[A] E) := finite_linearMap_of_finite_dual h N inf_le_left
  have : IsArtinianRing (A ⧸ Ideal.span {a} ^ j) := inferInstance
  have hfin : IsFiniteLength A (S →ₗ[A] E) := by
    refine isFiniteLength_of_isTorsionBySet (I := Ideal.span {a} ^ j) ?_
    rw [Ideal.span_singleton_pow, Module.isTorsionBySet_span_singleton_iff]
    refine fun f ↦ LinearMap.ext fun v ↦ ?_
    have hv : a ^ j • v = 0 :=
      Subtype.ext ((Submodule.mem_torsionBy_iff _ _).1 (Submodule.mem_inf.1 v.property).2)
    rw [LinearMap.smul_apply, ← map_smul, hv, map_zero, LinearMap.zero_apply]
  rw [← Module.length_ne_top_iff, hι.length_linearMap] at hfin
  exact Module.length_ne_top_iff.1 hfin

section Complete

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- Let `ρ` be a smooth `p`-power torsion representation of a compact pro-`p` group `G`. If the
invariant vectors killed by `p` form an Artinian module, then the dual of `V` is finitely generated
over `A[[G]]`. -/
theorem finite_completedDual_of_isArtinian [CompactSpace G] (hG : IsProP p G) [IsSmooth ρ]
    (hV : ∀ v : V, ∃ n : ℕ, (p : A) ^ n • v = 0) (hι : IsInjectiveEnvelope ι)
    (hart : IsArtinian A ↥(ρ.invariants ⊓ Submodule.torsionBy A V (p : A))) :
    letI := ρ.completedDualModule E
    Module.Finite (completedGroupAlgebra A G) (V →ₗ[A] E) := by
  let := ρ.completedDualModule E
  obtain ⟨n, f, hf⟩ := exists_forall_apply_eq_zero hG hV hι hart
  exact Module.finite_def.2 (Submodule.fg_def.2
    ⟨_, Set.finite_range f, (ρ.span_range_eq_top_iff_forall_eq_zero hι f).2 hf⟩)

variable [IsSmooth ρ] [IsArtinianRing (A ⧸ Ideal.span {(p : A)})]

/-- **Torsion admissibility is finite generation of the dual, for compact groups.** Let `G` be a
compact group with an open pro-`p` subgroup, `A` a complete Noetherian local ring with `A ⧸ (p)`
Artinian, and `E` an injective envelope of the residue field of `A`. A smooth `p`-power torsion
representation `V` of `G` is torsion-admissible if and only if its dual `Hom_A(V, E)` is finitely
generated over `A[[G]]`. -/
theorem isTorsionAdmissible_iff_finite_completedDual [CompactSpace G]
    (hG : ∃ P : OpenSubgroup G, IsProP p (P : Subgroup G))
    (hV : ∀ v : V, ∃ n : ℕ, (p : A) ^ n • v = 0) (hι : IsInjectiveEnvelope ι) :
    IsTorsionAdmissible (p : A) ρ ↔
      letI := ρ.completedDualModule E
      Module.Finite (completedGroupAlgebra A G) (V →ₗ[A] E) := by
  refine ⟨fun h ↦ ?_, .of_finite_dual hι _⟩
  obtain ⟨P, hP⟩ := hG
  let := ρ.completedDualModule E
  let := completedDualModule (ρ.comp (P : Subgroup G).subtype) E
  have hart : IsFiniteLength A ↥(invariants (ρ.comp (P : Subgroup G).subtype) ⊓
      Submodule.torsionBy A V (p : A)) := by
    have h1 := h.isFiniteLength P P.isClosed.isCompact 1
    rwa [pow_one] at h1
  exact (completedGroupAlgebra.finite_iff_finite A P.isOpen _
    (ρ.completedDualModule_comp_smul _ _)).1 <|
      finite_completedDual_of_isArtinian hP hV hι
        (isFiniteLength_iff_isNoetherian_isArtinian.1 hart).2

/-- **Torsion admissibility is finite generation of the dual.** Let `U` be any compact open
subgroup of `G` that has an open pro-`p` subgroup, `A` a complete Noetherian local ring with
`A ⧸ (p)` Artinian, and `E` an injective envelope of the residue field of `A`. A smooth `p`-power
torsion representation `V` of `G` is torsion-admissible if and only if its dual `Hom_A(V, E)` is
finitely generated over `A[[U]]`. In particular the latter condition does not depend on `U`. -/
theorem isTorsionAdmissible_iff_finite_completedDual_comp (U : OpenSubgroup G)
    [CompactSpace (U : Subgroup G)]
    (hU : ∃ P : OpenSubgroup (U : Subgroup G), IsProP p (P : Subgroup U))
    (hV : ∀ v : V, ∃ n : ℕ, (p : A) ^ n • v = 0) (hι : IsInjectiveEnvelope ι) :
    IsTorsionAdmissible (p : A) ρ ↔
      letI := completedDualModule (ρ.comp (U : Subgroup G).subtype) E
      Module.Finite (completedGroupAlgebra A (U : Subgroup G)) (V →ₗ[A] E) :=
  (isTorsionAdmissible_comp_openSubgroup_iff U).symm.trans
    (isTorsionAdmissible_iff_finite_completedDual hU hV hι)

omit [Small.{v} A] in
/-- **Torsion admissibility can be tested on one subgroup.** For a smooth `p`-power torsion
representation `V` and one compact open pro-`p` subgroup `P`, it is enough that the `P`-invariants
killed by `p` have finite length: neither smaller subgroups nor higher powers of `p` need to be
considered. -/
theorem isTorsionAdmissible_iff_isFiniteLength_of_isProP (P : OpenSubgroup G)
    [CompactSpace (P : Subgroup G)] (hP : IsProP p (P : Subgroup G))
    (hV : ∀ v : V, ∃ n : ℕ, (p : A) ^ n • v = 0) :
    IsTorsionAdmissible (p : A) ρ ↔ IsFiniteLength A
      ↥(invariants (ρ.comp (P : Subgroup G).subtype) ⊓ Submodule.torsionBy A V (p : A)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h.isFiniteLength P (isCompact_iff_compactSpace.2 ‹_›) 1
    rwa [pow_one] at h1
  · obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveEnvelope A (IsLocalRing.ResidueField A)
    exact (isTorsionAdmissible_comp_openSubgroup_iff P).1 <| .of_finite_dual hι _ <|
      finite_completedDual_of_isArtinian hP hV hι
        (isFiniteLength_iff_isNoetherian_isArtinian.1 h).2

omit [Small.{v} A] in
/-- **Quotients of torsion-admissible representations.** Let `U` be a compact open subgroup of `G`
that has an open pro-`p` subgroup and whose completed group algebra `A[[U]]` is left Noetherian.
Then every quotient of a smooth `p`-power torsion torsion-admissible representation of `G` is
torsion-admissible. -/
theorem IsTorsionAdmissible.of_surjective (U : OpenSubgroup G) [CompactSpace (U : Subgroup G)]
    (hU : ∃ P : OpenSubgroup (U : Subgroup G), IsProP p (P : Subgroup U))
    [IsNoetherianRing (completedGroupAlgebra A (U : Subgroup G))]
    [IsTorsionAdmissible (p : A) ρ] (hV : ∀ v : V, ∃ n : ℕ, (p : A) ^ n • v = 0)
    (f : ρ.IntertwiningMap σ) (hf : Surjective f) : IsTorsionAdmissible (p : A) σ := by
  have : IsSmooth σ := .of_surjective f hf
  have hW (w : W) : ∃ n : ℕ, (p : A) ^ n • w = 0 := by
    obtain ⟨v, rfl⟩ := hf w
    exact (hV v).imp fun n hn ↦ by rw [← map_smul, hn, map_zero]
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveEnvelope A (IsLocalRing.ResidueField A)
  -- The dual of the quotient is a submodule of the dual of `V`.
  let := completedDualModule (ρ.comp (U : Subgroup G).subtype) E
  let := completedDualModule (σ.comp (U : Subgroup G).subtype) E
  have := (isTorsionAdmissible_iff_finite_completedDual_comp U hU hV hι).1 ‹_›
  refine (isTorsionAdmissible_iff_finite_completedDual_comp U hU hW hι).2 <|
    Module.Finite.of_injective ((f.res (U : Subgroup G).subtype).completedDualMap E) ?_
  exact fun g h hgh ↦ LinearMap.ext fun w ↦ by
    obtain ⟨v, rfl⟩ := hf w
    simpa using LinearMap.congr_fun hgh v

end Complete

end Representation
