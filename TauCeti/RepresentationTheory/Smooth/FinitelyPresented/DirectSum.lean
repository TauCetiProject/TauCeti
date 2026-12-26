/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.FinitelyPresented
import TauCeti.RepresentationTheory.Smooth.CompactInduction.FiniteKernel
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius
import TauCeti.RingTheory.Length

/-!
# Finite direct sums of finitely presented smooth representations

Let `G` be a topological group with a compact open subgroup and `A` a commutative ring. This file
proves that a finite direct sum of representations of `G` over `A` that are finitely presented in
the smooth sense (`Representation.IsFinitelyPresented`) is finitely presented. No Noetherian
hypothesis on `A` is needed, in contrast with the closure under arbitrary extensions
(`Representation.IsFinitelyPresented.of_exact`).

The summands are given as quotients of compact inductions `c-Ind_{U_i}^G W_i` from different
compact open subgroups. The inducing subgroup of a presentation can be shrunk
(`Representation.IsFinitelyPresented.exists_forall_le_surjective`), so all of them may be taken
equal to one `U`, and the direct sum is then a quotient of `c-Ind_U^G (⊕ W_i)`.

## Main results

* `Representation.IsFinitelyPresented.exists_forall_le_surjective`: a finitely presented
  representation is, for every sufficiently small open subgroup `U'`, a quotient of a compact
  induction of finite length from `U'` by a subrepresentation of finite type.
* `Representation.IsFinitelyPresented.directSum`: a finite direct sum of finitely presented
  representations is finitely presented.

## References

* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique de la
  tour de Drinfeld*, Forum Math. Pi 11 (2023), e16, §1.1.2, p. 10.
* J. Shotton, *The category of finitely presented smooth mod p representations of GL₂(F)*,
  Documenta Mathematica 25 (2020), 143–157, Definition 2.3.
-/

public section

open scoped MonoidAlgebra DirectSum

universe u v

namespace Representation

variable {A : Type u} {G : Type v} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

section Shrink

variable {W : Type*} [AddCommGroup W] [Module A W]

/-- For open subgroups `U' ≤ U` with `U` compact and a smooth representation `τ` of `U` on a
finitely generated module, the intertwiner `c-Ind_{U'}^G τ → c-Ind_U^G τ` sending the
identity-coset vector of `w` to that of `w` is surjective with kernel of finite type. -/
private theorem exists_compactInduction_comp_inclusion_surjective [Module.Finite A W]
    {U U' : OpenSubgroup G} (hU : IsCompact (U : Set G)) (hle : (U' : Subgroup G) ≤ U)
    (τ : Representation A (U : Subgroup G) W) [IsSmooth τ]
    [IsSmooth (τ.comp (Subgroup.inclusion hle))] :
    ∃ F : IntertwiningMap (compactInduction (τ.comp (Subgroup.inclusion hle))).toRepresentation
        τ.compactInduction.toRepresentation,
      Function.Surjective F ∧ Module.Finite A[G] F.ker.toRepresentation.asModule := by
  let e := compactInductionUnit (τ := τ) U.isOpen
  let φ : IntertwiningMap (τ.comp (Subgroup.inclusion hle))
      (τ.compactInduction.toRepresentation.comp (U' : Subgroup G).subtype) :=
    e.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ fun g w ↦
      -- `g ∈ U'` acts on `c-Ind_U^G τ` through its image in `U`.
      IntertwiningMap.isIntertwining _ _ e (Subgroup.inclusion hle g) w
  let F := φ.compactInductionLift U'.isOpen
  have hF (w : W) : F (compactInductionUnit U'.isOpen w) = e w :=
    φ.compactInductionLift_apply_compactInductionUnit U'.isOpen w
  refine ⟨F, fun z ↦ ?_, IntertwiningMap.finite_asModule_ker_of_apply_compactInductionUnit
    U.isOpen U'.isOpen hU hle (π := IntertwiningMap.id _) Function.surjective_id ?_ F hF⟩
  · have hz : z ∈ Submodule.span A _ :=
      (span_range_compactInduction_compactInductionUnit_eq_top (τ := τ) U.isOpen
        Submodule.span_univ).symm ▸ Submodule.mem_top (x := z)
    refine (Submodule.span_le (p := LinearMap.range F.toLinearMap)).2 ?_ hz
    rintro _ ⟨⟨g, w, _⟩, rfl⟩
    exact ⟨_, (IntertwiningMap.isIntertwining _ _ F g (compactInductionUnit U'.isOpen w)).trans
      (by rw [hF])⟩
  · rw [LinearMap.ker_eq_bot.2 Function.injective_id]
    exact Submodule.fg_bot

end Shrink

omit [TopologicalSpace G] [SeparatelyContinuousMul G] in
/-- Let `P : σ → ⊕ ρ i` be an intertwiner out of a representation of finite type, for a finite
family `ρ`. If the inclusion of each `ρ i` lifts along `P` after composition with a surjection `p i`
with kernel of finite type, then `P` is surjective with kernel of finite type. -/
private theorem surjective_and_finite_asModule_ker_of_apply_eq_lof {ι : Type*} [Finite ι]
    [DecidableEq ι] {V V' : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]
    [∀ i, AddCommGroup (V' i)] [∀ i, Module A (V' i)] {M : Type*} [AddCommGroup M] [Module A M]
    {ρ : ∀ i, Representation A G (V i)} {ρ' : ∀ i, Representation A G (V' i)}
    {σ : Representation A G M} [Module.Finite A[G] σ.asModule]
    {p : ∀ i, IntertwiningMap (ρ' i) (ρ i)} (hp : ∀ i, Function.Surjective (p i))
    (hpk : ∀ i, Module.Finite A[G] (p i).ker.toRepresentation.asModule)
    {f : ∀ i, IntertwiningMap (ρ' i) σ} {P : IntertwiningMap σ (directSum ρ)}
    (hPf : ∀ i v, P (f i v) = IntertwiningMap.lof ρ i (p i v)) :
    Function.Surjective P ∧ Module.Finite A[G] P.ker.toRepresentation.asModule := by
  let F := IntertwiningMap.directSumToModule f
  have hPF : P.comp F = .directSumMap p := IntertwiningMap.directSum_ext fun i ↦ by
    ext v : 2
    simp [F, hPf]
  have hsurj : Function.Surjective (P.comp F) := by
    rw [hPF, ← IntertwiningMap.coe_toLinearMap, IntertwiningMap.directSumMap_toLinearMap]
    exact (DirectSum.lmap_surjective _).2 hp
  refine ⟨fun y ↦ ?_, IntertwiningMap.finite_asModule_ker_of_comp hsurj ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨F x, (IntertwiningMap.comp_apply _ _ _ P F x).symm⟩
  · rw [hPF]
    exact IntertwiningMap.finite_asModule_ker_directSumMap hpk

/-- For smooth representations `τ i` of an open subgroup `U`, finitely many surjections
`p i : c-Ind_U^G (τ i) → ρ i` with kernels of finite type give a surjection
`c-Ind_U^G (⊕ τ i) → ⊕ ρ i` with kernel of finite type, if `c-Ind_U^G (⊕ τ i)` is of finite
type. -/
private theorem exists_compactInduction_directSum_surjective {ι : Type*} [Finite ι]
    {U : OpenSubgroup G} {W V : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module A (W i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]
    {τ : ∀ i, Representation A (U : Subgroup G) (W i)} [∀ i, IsSmooth (τ i)]
    {ρ : ∀ i, Representation A G (V i)}
    [Module.Finite A[G] (directSum τ).compactInduction.toRepresentation.asModule]
    {p : ∀ i, IntertwiningMap (τ i).compactInduction.toRepresentation (ρ i)}
    (hp : ∀ i, Function.Surjective (p i))
    (hpk : ∀ i, Module.Finite A[G] (p i).ker.toRepresentation.asModule) :
    ∃ P : IntertwiningMap (directSum τ).compactInduction.toRepresentation (directSum ρ),
      Function.Surjective P ∧ Module.Finite A[G] P.ker.toRepresentation.asModule := by
  classical
  let φ (i : ι) : IntertwiningMap (τ i) ((directSum ρ).comp (U : Subgroup G).subtype) :=
    (((IntertwiningMap.lof ρ i).comp (p i)).res (U : Subgroup G).subtype).comp
      (compactInductionUnit U.isOpen)
  let P := (IntertwiningMap.directSumToModule φ).compactInductionLift U.isOpen
  -- On the summand `c-Ind_U^G (τ i)` the map `P` is `p i`.
  have hP (i : ι) :
      P.comp (compactInductionMap (.lof τ i)) = (IntertwiningMap.lof ρ i).comp (p i) :=
    IntertwiningMap.compactInduction_ext U.isOpen fun w hw ↦ by
      rw [← compactInductionUnit_apply U.isOpen w hw, IntertwiningMap.comp_apply,
        compactInductionMap_compactInductionUnit,
        IntertwiningMap.compactInductionLift_apply_compactInductionUnit, IntertwiningMap.lof_apply,
        IntertwiningMap.directSumToModule_lof, IntertwiningMap.comp_apply, IntertwiningMap.coe_res]
  refine ⟨P, surjective_and_finite_asModule_ker_of_apply_eq_lof
    (V' := fun i ↦ (τ i).compactInduction.toSubmodule)
    (M := (directSum τ).compactInduction.toSubmodule) (ρ := ρ)
    (ρ' := fun i ↦ (τ i).compactInduction.toRepresentation) (p := p)
    (f := fun i ↦ compactInductionMap (.lof τ i)) hp hpk fun i v ↦ ?_⟩
  exact (IntertwiningMap.comp_apply _ _ _ P _ v).symm.trans ((congrArg (fun F ↦ F v) (hP i)).trans
    (IntertwiningMap.comp_apply _ _ _ (.lof ρ i) (p i) v))

namespace IsFinitelyPresented

/-- **The inducing subgroup of a presentation can be shrunk.** For a finitely presented
representation `ρ` there is a compact open subgroup `U` such that, for every open subgroup
`U' ≤ U`, `ρ` is a quotient of a compact induction from `U'` of a smooth representation of finite
length by a subrepresentation of finite type. -/
theorem exists_forall_le_surjective {V : Type*} [AddCommGroup V] [Module A V]
    {ρ : Representation A G V} (h : IsFinitelyPresented ρ) :
    ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧ ∀ U' ≤ U,
      ∃ W : TauCeti.SmoothRep.{u} A (U' : Subgroup G), IsFiniteLength A W.obj.V ∧
        ∃ p : IntertwiningMap W.obj.ρ.compactInduction.toRepresentation ρ,
          Function.Surjective p ∧ Module.Finite A[G] p.ker.toRepresentation.asModule := by
  obtain ⟨U, W, hU, hW, p, hp, hpk⟩ := h.exists_surjective_finite_asModule_ker
  refine ⟨U, hU, fun U' hle ↦ ?_⟩
  have : IsNoetherian A W.obj.V := (isFiniteLength_iff_isNoetherian_isArtinian.1 hW).1
  have : IsSmooth (W.obj.ρ.comp (Subgroup.inclusion hle)) :=
    IsSmooth.comp (continuous_inclusion hle)
  obtain ⟨F, hF, hFk⟩ := exists_compactInduction_comp_inclusion_surjective hU hle W.obj.ρ
  exact ⟨TauCeti.SmoothRep.of (W.obj.ρ.comp (Subgroup.inclusion hle)), hW, p.comp F, hp.comp hF,
    IntertwiningMap.finite_asModule_ker_comp
      (V := (compactInduction (W.obj.ρ.comp (Subgroup.inclusion hle))).toSubmodule)
      (W := W.obj.ρ.compactInduction.toSubmodule) hF hFk hpk⟩

/-- A direct sum over `Fin n` of finitely presented representations is finitely presented. The
general statement `Representation.IsFinitelyPresented.directSum` follows by reindexing, which keeps
the coefficients of the presentation in the universe of `A`. -/
private theorem directSum_fin {n : ℕ} {V : Fin n → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module A (V i)] {ρ : ∀ i, Representation A G (V i)}
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G)) (h : ∀ i, IsFinitelyPresented (ρ i)) :
    IsFinitelyPresented (Representation.directSum ρ) := by
  obtain ⟨U₀, hU₀⟩ := hG
  choose U _ hUp using fun i ↦ (h i).exists_forall_le_surjective
  -- One compact open subgroup `U'` inducing presentations of all summands.
  let K : OpenSubgroup G := ⟨⨅ i, (U i : Subgroup G), by
    -- The carrier of a subgroup is its coercion to a set.
    have h : IsOpen ((⨅ i, (U i : Subgroup G) : Subgroup G) : Set G) := by
      rw [Subgroup.coe_iInf]
      exact isOpen_iInter_of_finite fun i ↦ (U i).isOpen
    exact h⟩
  let U' : OpenSubgroup G := U₀ ⊓ K
  have hU' : IsCompact (U' : Set G) := hU₀.inter_right K.isClosed
  choose W hW p hp hpk using fun i ↦
    hUp i U' (inf_le_right.trans fun _ hg ↦ Subgroup.mem_iInf.1 hg i)
  let σ : Representation A (U' : Subgroup G) (⨁ i, (W i).obj.V) :=
    Representation.directSum fun i ↦ (W i).obj.ρ
  have hσ : IsFiniteLength A (⨁ i, (W i).obj.V) :=
    (DirectSum.linearEquivFunOnFintype A (Fin n) fun i ↦ (W i).obj.V).symm.isFiniteLength
      (.pi hW)
  have hσP := isFinitelyPresented_compactInduction hU' σ hσ
  have := hσP.finite_asModule
  obtain ⟨P, hP, hPk⟩ := exists_compactInduction_directSum_surjective hp hpk
  exact isFinitelyPresented_iff_exists_surjective_finite_asModule_ker.2
    ⟨U', TauCeti.SmoothRep.of σ, hU', hσ, P, hP, hPk⟩

/-- **Finite direct sums of finitely presented representations are finitely presented**, over any
commutative ring, if the group has a compact open subgroup. The last hypothesis only matters for
the empty sum: a finitely presented summand provides such a subgroup. -/
theorem directSum {ι : Type*} [Finite ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module A (V i)] {ρ : ∀ i, Representation A G (V i)}
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G)) (h : ∀ i, IsFinitelyPresented (ρ i)) :
    IsFinitelyPresented (Representation.directSum ρ) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact (directSum_fin hG fun j ↦ h (e.symm j)).of_equiv (directSumEquivCongrLeft ρ e).symm

end IsFinitelyPresented

end Representation
