/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.RepresentationTheory.FinitelyGenerated
public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Rep.ChangeOfGroup
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius
import TauCeti.RingTheory.Length
import TauCeti.Topology.Algebra.Group.FiniteType
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Finitely generated smooth representations

A representation `ρ` of a group `G` on an `A`-module `V` is *finitely generated* when `V` is a
finitely generated module over the group algebra `A[G]`, that is
`Module.Finite A[G] ρ.asModule`. This file proves that a smooth representation of a topological
group is finitely generated exactly when it is a quotient of a finite direct sum
`⊕_{i < n} A[G ⧸ U_i]` of permutation representations on the cosets of open subgroups `U_i`, and,
for a locally profinite group, of compact open subgroups `U_i`.

Both directions are algebraic (`TauCeti.RepresentationTheory.FinitelyGenerated`): generators
`v_i` give a surjection from `⊕_{i < n} A[G ⧸ U_i]` for any subgroups `U_i` fixing `v_i`
(`Representation.exists_surjective_of_finite_asModule`), which for a smooth representation may
be taken open, or compact open; conversely each `A[G ⧸ U]` is finitely generated, and finite
generation passes to finite direct sums and quotients.

## Main results

* `Representation.finite_asModule_iff_exists_surjective`: a smooth representation is finitely
  generated exactly when it is a quotient of `⊕_{i < n} A[G ⧸ U_i]` with `U_i` open.
* `Representation.finite_asModule_iff_exists_surjective_isCompact`: for a locally profinite
  group, the `U_i` may be taken compact open.

* `OpenSubgroup.exists_span_eq_top_forall_mem_invariants_of_finite`: given a compact open
  subgroup, a finitely generated smooth representation has finitely many generators fixed by a
  compact open subgroup contained in it.
* `OpenSubgroup.exists_compactInduction_surjective_of_finite`: given a compact open subgroup,
  a finitely generated smooth representation is a quotient of compact induction from a compact
  open subgroup contained in it, with finitely generated trivial coefficients.
* `Representation.exists_compactInduction_surjective_isFiniteLength`,
  `Representation.exists_compactInduction_surjective_isFiniteLength_of_isTorsion`:
  when the group has a compact open subgroup and the finitely generated submodules of the
  representation have finite length, for instance when it is torsion over a Noetherian ring of
  dimension at most one, the coefficients can be taken of finite length. These quotients
  supply finite-length inducing data for finiteness and presentation arguments.
* `Representation.finite_asModule_comp_subtype_of_isCompact`: if `G = P C` with `C` compact, a
  finitely generated smooth representation of `G` is finitely generated over the subgroup `P`.
* `Representation.exists_finite_forall_exists_apply_eq`: if `G ⧸ P` is compact, the orbit of
  a smooth vector of a representation of `G` is covered by finitely many `P`-orbits, and
  `Representation.finite_asModule_comp_subtype_of_compactSpace_quotient`: a finitely generated
  smooth representation of `G` is finitely generated over `P`.
* `Representation.exists_isOpen_forall_apply_eq_of_forall_mem`: a linear map between smooth
  representations that is equivariant for a normal subgroup `Z` is equivariant for an open subgroup
  containing `Z`, if the source is finitely generated over `Z`.
* `Representation.finite_of_finite_asModule_of_compactSpace`: a finitely generated smooth
  representation of a compact group is a finitely generated `A`-module; in particular an irreducible
  one is (`Representation.finite_of_isSimpleOrder_of_compactSpace`).
* `OpenSubgroup.exists_subrepresentation_compactInductionLift_surjective`: a finitely generated
  smooth representation is a quotient of the compact induction, from a given compact open subgroup
  `U`, of a `U`-stable finitely generated submodule.
* `Representation.finite_asModule_compactInduction`: compact induction from an open subgroup `H` of
  a smooth representation that is finitely generated over `A[H]`, for instance over `A`, is
  finitely generated.
* `Representation.finite_asModule_iff_exists_compactInduction_surjective`: when the group has a
  compact open subgroup and the finitely generated submodules of a smooth representation have
  finite length, finite type is equivalent to being a quotient of compact induction from a
  compact open subgroup of a finite-length trivial module (the converse of
  `Representation.exists_compactInduction_surjective_isFiniteLength`).

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §2.2, Theorem 3 and its proof, p. 13 (over `ℂ`, every smooth
  representation is a quotient of a direct sum of the modules `H(G) e_K ≅ ℂ[G ⧸ K]`).
* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups* (1995 draft), §3.2, pp. 33–34, and Theorem 3.3.1, p. 35 (the reduction in
  `Representation.finite_asModule_comp_subtype_of_isCompact`, for a parabolic subgroup `P`).
* J. Shotton, *The category of finitely presented smooth mod p representations of GL₂(F)*,
  Documenta Mathematica 25 (2020), 143–157, Lemma 2.4 (the compact-induction quotient
  construction in `OpenSubgroup.exists_compactInduction_surjective_of_finite`).
* P. Colmez, G. Dospinescu, and W. Nizioł, *Factorisation de la cohomologie étale p-adique
  de la tour de Drinfeld*, Forum of Mathematics, Pi 11 (2023), e16, §1.1.2, p. 10
  (the finite-length coefficient version in
  `Representation.exists_compactInduction_surjective_isFiniteLength_of_isTorsion`), and
  Proposition 1.19, p. 17 (compact induction from a prescribed compact open subgroup in
  `OpenSubgroup.exists_subrepresentation_compactInductionLift_surjective`).
-/

public section

open scoped MonoidAlgebra Pointwise

namespace Representation

variable {A G V : Type*} [CommSemiring A] [Group G] [AddCommMonoid V] [Module A V]
  {ρ : Representation A G V}

variable [TopologicalSpace G]

/-- **Finitely generated smooth representations are quotients of permutation representations.**
A smooth representation is finitely generated over `A[G]` exactly when it is a quotient of a
finite direct sum `⊕_{i < n} A[G ⧸ U_i]` for open subgroups `U_i`. -/
theorem finite_asModule_iff_exists_surjective [IsSmooth ρ] :
    Module.Finite A[G] ρ.asModule ↔
      ∃ (n : ℕ) (U : Fin n → OpenSubgroup G)
        (f : IntertwiningMap (directSum fun i ↦ ofMulAction A G (G ⧸ (U i : Subgroup G))) ρ),
        Function.Surjective f := by
  refine ⟨fun _ ↦ ?_, fun ⟨n, U, f, hf⟩ ↦ finite_asModule_of_surjective f hf⟩
  obtain ⟨n, U, hU, hf⟩ := exists_surjective_of_finite_asModule (ρ := ρ)
    (P := fun U ↦ IsOpen (U : Set G)) fun v ↦ ⟨ρ.stabilizer v, IsSmooth.isOpen_stabilizer v, le_rfl⟩
  exact ⟨n, fun i ↦ ⟨U i, hU i⟩, hf⟩

/-- For a locally profinite group, a smooth representation is finitely generated over `A[G]`
exactly when it is a quotient of a finite direct sum `⊕_{i < n} A[G ⧸ U_i]` for compact open
subgroups `U_i`. -/
theorem finite_asModule_iff_exists_surjective_isCompact [NonarchimedeanGroup G]
    [WeaklyLocallyCompactSpace G] [IsSmooth ρ] :
    Module.Finite A[G] ρ.asModule ↔
      ∃ (n : ℕ) (U : Fin n → OpenSubgroup G), (∀ i, IsCompact (U i : Set G)) ∧
        ∃ f : IntertwiningMap (directSum fun i ↦ ofMulAction A G (G ⧸ (U i : Subgroup G))) ρ,
          Function.Surjective f := by
  refine ⟨fun _ ↦ ?_, fun ⟨n, U, _, f, hf⟩ ↦ finite_asModule_of_surjective f hf⟩
  obtain ⟨n, U, hU, hf⟩ := exists_surjective_of_finite_asModule (ρ := ρ)
    (P := fun U ↦ IsOpen (U : Set G) ∧ IsCompact (U : Set G)) fun v ↦ by
      obtain ⟨U, hU, hUv⟩ := mem_smoothVectors_iff_exists_isCompact_openSubgroup.1
        (IsSmooth.mem_smoothVectors (ρ := ρ) v)
      exact ⟨U, ⟨U.isOpen, hU⟩, hUv⟩
  exact ⟨n, fun i ↦ ⟨U i, (hU i).1⟩, fun i ↦ (hU i).2, hf⟩

variable (ρ) in
/-- **Restriction to a cocompact subgroup keeps finite generation.** Let `P` be a subgroup of `G`
with `G = P C` for a compact set `C`. A smooth representation that is finitely generated over
`A[G]` is finitely generated over `A[P]`: each generator has finitely many translates by `C`, and
these translates generate over `P`. -/
theorem finite_asModule_comp_subtype_of_isCompact [ContinuousConstSMul G G] [IsSmooth ρ]
    {P : Subgroup G} {C : Set G} (hC : IsCompact C) (hPC : (P : Set G) * C = Set.univ)
    [Module.Finite A[G] ρ.asModule] : Module.Finite A[P] (asModule (ρ.comp P.subtype)) := by
  refine ρ.finite_asModule_comp_of_finite_image P.subtype (fun g ↦ ?_) fun v ↦
    (ρ.isLocallyConstant_orbit v).finite_image_of_isCompact hC
  obtain ⟨p, hp, c, hc, h⟩ := Set.mem_mul.1 (hPC ▸ Set.mem_univ g)
  exact ⟨⟨p, hp⟩, c, hc, h⟩

/-- **Orbits are finite modulo a cocompact subgroup.** Let `P` be a subgroup of `G` with `G ⧸ P`
compact. The orbit of a smooth vector of a representation of `G` is contained in the union of the
`P`-orbits of finitely many vectors. -/
theorem exists_finite_forall_exists_apply_eq {A V : Type*} [Semiring A] [AddCommMonoid V]
    [Module A V] (ρ : Representation A G V) [SeparatelyContinuousMul G] (P : Subgroup G)
    [CompactSpace (G ⧸ P)] {v : V} (hv : v ∈ ρ.smoothVectors) :
    ∃ T : Set V, T.Finite ∧ ∀ g, ∃ p : P, ∃ w ∈ T, ρ g v = ρ p w := by
  have := P.finite_doubleCoset_of_compactSpace_quotient _ (mem_smoothVectors_iff.1 hv)
  refine ⟨_, Set.finite_range fun q : DoubleCoset.Quotient (P : Set G) (ρ.stabilizer v) ↦
    ρ q.out v, fun g ↦ ?_⟩
  obtain ⟨p, hp, u, hu, h⟩ := DoubleCoset.mk_out_eq_mul P (ρ.stabilizer v) g
  refine ⟨⟨p, hp⟩⁻¹, _, ⟨DoubleCoset.mk P (ρ.stabilizer v) g, congrArg (ρ · v) h⟩, ?_⟩
  rw [map_mul, mul_apply_eq_comp, mem_stabilizer.1 hu, ← mul_apply_eq_comp, ← map_mul]
  simp

variable (ρ) in
/-- **Restriction to a cocompact subgroup keeps finite generation**, without a compact set of
representatives as in `Representation.finite_asModule_comp_subtype_of_isCompact`. If `G ⧸ P` is
compact, a smooth representation that is finitely generated over `A[G]` is finitely generated over
`A[P]`. -/
theorem finite_asModule_comp_subtype_of_compactSpace_quotient [SeparatelyContinuousMul G]
    [IsSmooth ρ] (P : Subgroup G) [CompactSpace (G ⧸ P)] [Module.Finite A[G] ρ.asModule] :
    Module.Finite A[P] (asModule (ρ.comp P.subtype)) :=
  ρ.finite_asModule_comp_of_forall_exists_finite P.subtype
    fun v ↦ ρ.exists_finite_forall_exists_apply_eq P (IsSmooth.mem_smoothVectors v)

variable (ρ) in
/-- **A linear map equivariant for a normal subgroup is equivariant for an open subgroup.** Let `ρ`
and `σ` be smooth representations of `G`, and `Z` a normal subgroup over which `ρ` is finitely
generated, for instance one with `G ⧸ Z` compact if `ρ` is finitely generated
(`Representation.finite_asModule_comp_subtype_of_compactSpace_quotient`). Then a `Z`-equivariant
linear map from `ρ` to `σ` is equivariant for an open subgroup containing `Z`. -/
theorem exists_isOpen_forall_apply_eq_of_forall_mem [SeparatelyContinuousMul G] {W : Type*}
    [AddCommMonoid W] [Module A W] {σ : Representation A G W} [IsSmooth ρ] [IsSmooth σ]
    {Z : Subgroup G} [Z.Normal] [Module.Finite A[Z] (asModule (ρ.comp Z.subtype))] (p : V →ₗ[A] W)
    (hp : ∀ z ∈ Z, ∀ v, p (ρ z v) = σ z (p v)) :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ Z ≤ H ∧ ∀ h ∈ H, ∀ v, p (ρ h v) = σ h (p v) := by
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := A[Z]) (M := asModule (ρ.comp Z.subtype))
  -- `S` fixes the generators of `ρ` over `Z`, and their images under `p`.
  let S : Subgroup G := ⨅ w ∈ T,
    ρ.stabilizer (asModuleEquiv _ w) ⊓ σ.stabilizer (p (asModuleEquiv _ w))
  have hSo : IsOpen (S : Set G) := by
    simp only [S, Subgroup.coe_iInf]
    exact T.finite_toSet.isOpen_biInter fun w _ ↦
      (IsSmooth.isOpen_stabilizer _).inter (IsSmooth.isOpen_stabilizer _)
  have hS (s : G) (hs : s ∈ S) : p ∘ₗ ρ s = σ s ∘ₗ p := by
    refine LinearMap.ext_on (span_biUnion_range_apply_eq_top (ρ.comp Z.subtype) hT) ?_
    simp only [Set.EqOn, Set.mem_iUnion, Set.mem_range, forall_exists_index]
    rintro _ w hw ⟨z, hz⟩ rfl
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hs w) hw)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.subtype_apply]
    generalize asModuleEquiv (ρ.comp Z.subtype) w = v at h1 h2 ⊢
    have hρ : ρ s (ρ z v) = ρ (s * z * s⁻¹) v := by
      simpa [mem_stabilizer.1 h1] using (ρ.isIntertwiningMap_conj s).isIntertwining z v
    have hσ : σ s (σ z (p v)) = σ (s * z * s⁻¹) (p v) := by
      simpa [mem_stabilizer.1 h2] using (σ.isIntertwiningMap_conj s).isIntertwining z (p v)
    calc p (ρ s (ρ z v))
      _ = σ (s * z * s⁻¹) (p v) := by rw [hρ, hp _ (‹Z.Normal›.conj_mem z hz s)]
      _ = σ s (p (ρ z v)) := by rw [hp z hz, hσ]
  refine ⟨S ⊔ Z, Subgroup.isOpen_mono le_sup_left hSo, le_sup_right, fun h hh v ↦ ?_⟩
  obtain ⟨s, hs, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hh
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ← hp z hz]
  exact LinearMap.congr_fun (hS s hs) _

variable (ρ) in
/-- **Finitely generated smooth representations of a compact group are finite modules.** A smooth
representation of a compact group that is finitely generated over `A[G]` is finitely generated as an
`A`-module. -/
theorem finite_of_finite_asModule_of_compactSpace [ContinuousConstSMul G G] [CompactSpace G]
    [IsSmooth ρ] [Module.Finite A[G] ρ.asModule] : Module.Finite A V := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A[G]) (M := ρ.asModule)
  -- Each generator has finitely many translates, and all these translates span `V` over `A`.
  exact ⟨Submodule.fg_def.2 ⟨_, s.finite_toSet.biUnion fun v _ ↦
    (ρ.isLocallyConstant_orbit _).range_finite, ρ.span_biUnion_range_apply_eq_top hs⟩⟩

variable (ρ) in
/-- An irreducible smooth representation of a compact group is a finitely generated module. Over a
field the last instance hypothesis is `ρ.IsIrreducible`. -/
theorem finite_of_isSimpleOrder_of_compactSpace [ContinuousConstSMul G G] [CompactSpace G]
    [IsSmooth ρ] [IsSimpleOrder (Subrepresentation ρ)] : Module.Finite A V :=
  have := ρ.finite_asModule_of_isSimpleOrder
  ρ.finite_of_finite_asModule_of_compactSpace

/-- **Compact induction of a finitely generated representation is finitely generated.** For an open
subgroup `H` and a smooth representation `τ` of `H` that is finitely generated over `A[H]`, for
instance one on a finitely generated `A`-module, the compact induction `c-Ind_H^G τ` is finitely
generated over `A[G]`, by the identity-coset vectors of generators of `τ`. -/
theorem finite_asModule_compactInduction [SeparatelyContinuousMul G] {H : Subgroup G}
    (hH : IsOpen (H : Set G)) {W : Type*} [AddCommMonoid W] [Module A W]
    (τ : Representation A H W) [IsSmooth τ] [Module.Finite A[H] τ.asModule] :
    Module.Finite A[G] τ.compactInduction.toRepresentation.asModule := by
  obtain ⟨s, hsfin, hs⟩ := Submodule.fg_def.1 (Module.Finite.fg_top (R := A[H]) (M := τ.asModule))
  let S := (fun w ↦ τ.compactInduction.toRepresentation.asModuleEquiv.symm
    (compactInductionUnit hH (τ.asModuleEquiv w))) '' s
  refine ⟨Submodule.fg_def.2 ⟨S, hsfin.image _, eq_top_iff.2 fun x _ ↦ ?_⟩⟩
  -- The `A[G]`-span of `S` contains the `A`-span of all translates of identity-coset vectors of the
  -- `H`-translates of `s`, which span `τ` over `A`.
  have hle : Submodule.span A (Set.range fun p : G × (⋃ v ∈ s, Set.range fun h ↦
        τ h (τ.asModuleEquiv v)) ↦
      τ.compactInduction.toRepresentation p.1 (compactInductionUnit hH (p.2 : W))) ≤
      ((Submodule.span A[G] S).restrictScalars A).comap
        τ.compactInduction.toRepresentation.asModuleEquiv.symm.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨g, w, hw⟩, rfl⟩
    obtain ⟨v, hv, h, rfl⟩ := Set.mem_iUnion₂.1 hw
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
      Submodule.restrictScalars_mem, asModuleEquiv_symm_map_rho, IntertwiningMap.isIntertwining,
      MonoidHom.comp_apply]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, hv, rfl⟩))
  rw [span_range_compactInduction_compactInductionUnit_eq_top hH
    (τ.span_biUnion_range_apply_eq_top hs)] at hle
  simpa only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    Submodule.restrictScalars_mem] using
    hle (Submodule.mem_top (x := τ.compactInduction.toRepresentation.asModuleEquiv x))

/-- Given a compact open subgroup `U`, a finitely generated smooth representation `ρ` is a quotient
of `c-Ind_U^G S` for a `U`-stable finitely generated submodule `S`, through the extension of the
inclusion `S → ρ`: one may take for `S` the span of the `U`-translates of finitely many
generators. See Colmez–Dospinescu–Nizioł (2023), Proposition 1.19, p. 17. -/
theorem _root_.OpenSubgroup.exists_subrepresentation_compactInductionLift_surjective
    [SeparatelyContinuousMul G] [IsSmooth ρ] [Module.Finite A[G] ρ.asModule] (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) :
    ∃ S : Subrepresentation (ρ.comp (U : Subgroup G).subtype), Module.Finite A S.toSubmodule ∧
      Function.Surjective (S.subtype.compactInductionLift U.isOpen) := by
  have : CompactSpace (U : Subgroup G) := isCompact_iff_compactSpace.1 hU
  have : SeparatelyContinuousMul (U : Subgroup G) :=
    (U : Subgroup G).toSubmonoid.separatelyContinuousMul
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := A[G]) (M := ρ.asModule)
  let σ : Representation A (U : Subgroup G) V := ρ.comp (U : Subgroup G).subtype
  let S : Subrepresentation σ := Subrepresentation.ofSubmodule'
    (Submodule.span A[(U : Subgroup G)] (Set.range fun i ↦
      σ.asModuleEquiv.symm (ρ.asModuleEquiv (s i))))
  have hsS (i) : ρ.asModuleEquiv (s i) ∈ S :=
    Subrepresentation.mem_ofSubmodule'_iff.2 (Submodule.subset_span ⟨i, rfl⟩)
  have : Module.Finite A[(U : Subgroup G)] S.asSubmodule := by
    have h : S.asSubmodule = Submodule.span _ _ :=
      Subrepresentation.subrepresentationSubmoduleOrderIso.right_inv _
    rw [h]
    exact Module.Finite.span_of_finite _ (Set.finite_range _)
  have : Module.Finite A[(U : Subgroup G)] S.toRepresentation.asModule :=
    .equiv S.asModuleEquivAsSubmodule.symm
  refine ⟨S, S.toRepresentation.finite_of_finite_asModule_of_compactSpace,
    IntertwiningMap.surjective_of_span_eq_top _ hs fun i ↦ ?_⟩
  simpa only [Subrepresentation.coe_subtype] using
    S.subtype.mem_range_compactInductionLift U.isOpen
      (IsSmooth.isOpen_stabilizer (ρ := S.toRepresentation) ⟨_, hsS i⟩)

end Representation

namespace Representation

variable {A G V : Type*} [CommRing A] [Group G] [AddCommGroup V] [Module A V]
  [TopologicalSpace G] [SeparatelyContinuousMul G] {ρ : Representation A G V}

/-- Given a compact open subgroup `U₀`, a finitely generated smooth representation has a finite
family of generators over `A[G]` all fixed by one compact open subgroup `U ≤ U₀`: the intersection
of `U₀` with the open stabilizers of the generators. -/
theorem _root_.OpenSubgroup.exists_span_eq_top_forall_mem_invariants_of_finite
    [IsSmooth ρ] [Module.Finite A[G] ρ.asModule]
    (U₀ : OpenSubgroup G) (hU₀ : IsCompact (U₀ : Set G)) :
    ∃ (n : ℕ) (s : Fin n → ρ.asModule), Submodule.span A[G] (Set.range s) = ⊤ ∧
      ∃ U : OpenSubgroup G, U ≤ U₀ ∧ IsCompact (U : Set G) ∧
        ∀ i, ρ.asModuleEquiv (s i) ∈ invariants (ρ.comp (U : Subgroup G).subtype) := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := A[G]) (M := ρ.asModule)
  have hK : IsOpen ((⨅ i, ρ.stabilizer (ρ.asModuleEquiv (s i)) : Subgroup G) : Set G) := by
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i ↦ IsSmooth.isOpen_stabilizer _
  let K : OpenSubgroup G := ⟨_, hK⟩
  refine ⟨n, s, hs, U₀ ⊓ K, inf_le_left, hU₀.inter_right K.isClosed, fun i ↦ ?_⟩
  exact (mem_invariants _ _).2 fun g ↦
    mem_stabilizer.1 (Subgroup.mem_iInf.1 (inf_le_right (a := U₀) g.property) i)

/-- Given a compact open subgroup `U₀`, a finitely generated smooth representation is a
quotient of compact induction from a compact open subgroup of `U₀` acting trivially on a finite
module. The construction uses the finite-generator argument of Shotton (2020), Lemma 2.4;
see also Colmez–Dospinescu–Nizioł (2023), §1.1.2, p. 10. -/
theorem _root_.OpenSubgroup.exists_compactInduction_surjective_of_finite
    [IsSmooth ρ] [Module.Finite A[G] ρ.asModule]
    (U₀ : OpenSubgroup G) (hU₀ : IsCompact (U₀ : Set G)) :
    ∃ U : OpenSubgroup G, U ≤ U₀ ∧ IsCompact (U : Set G) ∧
      ∃ S : Submodule A V, Module.Finite A S ∧
      ∃ f : IntertwiningMap (trivial A (U : Subgroup G) S).compactInduction.toRepresentation ρ,
        Function.Surjective f := by
  obtain ⟨n, s, hs, U, hUU₀, hU, hv⟩ :=
    U₀.exists_span_eq_top_forall_mem_invariants_of_finite (ρ := ρ) hU₀
  let v (i : Fin n) : V := ρ.asModuleEquiv (s i)
  let S := Submodule.span A (Set.range v)
  have hS : S ≤ invariants (ρ.comp (U : Subgroup G).subtype) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hv i
  let f : IntertwiningMap (trivial A (U : Subgroup G) S) (ρ.comp (U : Subgroup G).subtype) :=
    S.subtype.intertwiningMap_of_isIntertwiningMap _ _ fun g x ↦
      ((mem_invariants _ _).1 (hS x.property) g).symm
  let F := f.compactInductionLift U.isOpen
  refine ⟨U, hUU₀, hU, S, Module.Finite.span_of_finite A (Set.finite_range v),
    F, F.surjective_of_span_eq_top hs fun i ↦ ?_⟩
  exact f.mem_range_compactInductionLift U.isOpen
    (IsSmooth.isOpen_stabilizer (ρ := trivial A (U : Subgroup G) S)
      ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩)

/-- If `G` admits a compact open subgroup, a smooth representation of finite type whose finitely
generated submodules have finite length is a quotient of compact induction from a compact open
subgroup acting trivially on a finite-length module. The construction starts with the quotient
argument of Shotton (2020), Lemma 2.4. -/
theorem exists_compactInduction_surjective_isFiniteLength [IsSmooth ρ]
    [Module.Finite A[G] ρ.asModule] (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    (hfl : ∀ S : Submodule A V, S.FG → IsFiniteLength A S) :
    ∃ (U : OpenSubgroup G) (S : Submodule A V), IsCompact (U : Set G) ∧ IsFiniteLength A S ∧
      ∃ f : IntertwiningMap (trivial A (U : Subgroup G) S).compactInduction.toRepresentation ρ,
        Function.Surjective f := by
  obtain ⟨U₀, hU₀⟩ := hG
  obtain ⟨U, _, hU, S, hfin, f, hf⟩ := U₀.exists_compactInduction_surjective_of_finite (ρ := ρ) hU₀
  exact ⟨U, S, hU, hfl S (Module.Finite.iff_fg.1 hfin), f, hf⟩

/-- If `G` admits a compact open subgroup, a smooth torsion representation of finite type
over the group algebra of a Noetherian ring of dimension at most one is a quotient of
compact induction from a compact open subgroup acting trivially on a finite-length module.
The construction starts with the quotient argument of Shotton (2020), Lemma 2.4.
For the finite-length version over a ring of integers, see Colmez–Dospinescu–Nizioł (2023),
§1.1.2, p. 10. -/
theorem exists_compactInduction_surjective_isFiniteLength_of_isTorsion
    [IsNoetherianRing A]
    [Ring.KrullDimLE 1 A] [IsSmooth ρ] [Module.Finite A[G] ρ.asModule]
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G)) (ht : Module.IsTorsion A V) :
    ∃ (U : OpenSubgroup G) (S : Submodule A V), IsCompact (U : Set G) ∧ IsFiniteLength A S ∧
      ∃ f : IntertwiningMap (trivial A (U : Subgroup G) S).compactInduction.toRepresentation ρ,
        Function.Surjective f :=
  exists_compactInduction_surjective_isFiniteLength hG fun S hS ↦
    have : Module.Finite A S := Module.Finite.iff_fg.2 hS
    have htS : Module.IsTorsion A S := fun x ↦ by
      obtain ⟨a, ha⟩ := ht (x := (x : V))
      exact ⟨a, Subtype.ext ha⟩
    htS.isFiniteLength

/-- **Finite type is being a quotient of one compact induction of finite length.** If `G` admits
a compact open subgroup, a smooth representation whose finitely generated submodules have finite
length, for instance a torsion one over a Noetherian ring of dimension at most one, is finitely
generated over `A[G]` exactly when it is a quotient of compact induction from a compact open
subgroup acting trivially on a finite-length module. The forward direction is
`Representation.exists_compactInduction_surjective_isFiniteLength`; the converse holds for every
open subgroup and every smooth finitely generated coefficient module
(`Representation.finite_asModule_compactInduction`). See Colmez–Dospinescu–Nizioł (2023), §1.1.2,
p. 10. -/
theorem finite_asModule_iff_exists_compactInduction_surjective [IsSmooth ρ]
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    (hfl : ∀ S : Submodule A V, S.FG → IsFiniteLength A S) :
    Module.Finite A[G] ρ.asModule ↔
      ∃ (U : OpenSubgroup G) (S : Submodule A V), IsCompact (U : Set G) ∧ IsFiniteLength A S ∧
        ∃ f : IntertwiningMap (trivial A (U : Subgroup G) S).compactInduction.toRepresentation ρ,
          Function.Surjective f := by
  refine ⟨fun _ ↦ exists_compactInduction_surjective_isFiniteLength hG hfl,
    fun ⟨U, S, _, hS, f, hf⟩ ↦ ?_⟩
  have : IsNoetherian A S := (isFiniteLength_iff_isNoetherian_isArtinian.1 hS).1
  have := finite_asModule_compactInduction U.isOpen (trivial A (U : Subgroup G) S)
  exact finite_asModule_of_surjective f hf

end Representation
