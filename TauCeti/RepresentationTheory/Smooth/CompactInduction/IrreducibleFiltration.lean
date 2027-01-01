/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.RelSeries
public import TauCeti.RepresentationTheory.Smooth.Category
public import TauCeti.RepresentationTheory.Smooth.FinitelyGenerated
public import TauCeti.RepresentationTheory.Subrepresentation.Quotient
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Intertwining.Transport
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius
import TauCeti.RingTheory.Artinian.FiniteLength

/-!
# Filtrations by quotients of compact inductions of irreducible representations

Let `G` be a topological group with a compact open subgroup `K`, and let `ρ` be a smooth
representation of `G` over a commutative ring `A` whose finitely generated `A`-submodules have
finite length, for instance any smooth representation over a field. This file proves that `ρ` is
finitely generated over `A[G]` exactly when it has a finite filtration
`0 = V₀ ≤ V₁ ≤ ⋯ ≤ V_r = ρ` by subrepresentations such that each `V_{i+1} ⧸ V_i` is a quotient of
`c-Ind_K^G W_i` for an irreducible smooth representation `W_i` of `K`.

For `G = GL₂(F) ⧸ ϖ^ℤ` and `K = GL₂(𝒪_F)`, with `F` a finite extension of `ℚ_p` and `A` a finite
field of characteristic `p`, this reduces statements about smooth representations of finite type to
the quotients of the compact inductions of irreducible representations of `K`.

The filtration comes from a composition series of a `K`-stable submodule `W` of finite length that
generates `ρ`: the subrepresentation `V_S` attached to `S ≤ W` is the image of
`c-Ind_K^G S → c-Ind_K^G W → ρ`. For `S, T ≤ W`, the quotient `V_T ⧸ (V_S ⊓ V_T)` is a quotient of
`c-Ind_K^G (T ⧸ (S ⊓ T))`
(`Representation.IntertwiningMap.exists_compactInduction_quotient_surjective`).

Irreducibility over a commutative ring is stated as `IsSimpleOrder (Subrepresentation σ)`, which
over a field is `Representation.IsIrreducible σ`.

## Main definitions

* `Representation.IsQuotientOfCompactInductionOfIrreducible σ K`: `σ` is a quotient of `c-Ind_K^G W`
  for an irreducible smooth representation `W` of `K`.

## Main results

* `Representation.finite_asModule_iff_exists_relSeries`: a smooth representation whose finitely
  generated submodules have finite length is finitely generated over `A[G]` exactly when it has a
  finite filtration with graded pieces quotients of compact inductions from `K` of irreducible
  smooth representations.
  Its two directions are `Representation.exists_relSeries_of_compactInduction_surjective`, for any
  quotient of the compact induction of a finite-length representation of an open subgroup `K`, and
  `Representation.finite_asModule_of_relSeries`.
* `Representation.finite_asModule_iff_exists_relSeries_of_field`: the same over a field, without
  the hypothesis on submodules.
* `Representation.isQuotientOfCompactInductionOfIrreducible_of_isSimpleOrder`: an irreducible smooth
  representation whose finitely generated submodules have finite length is itself a quotient of such
  a compact induction, for `K` compact open; over a field, where the condition on submodules is
  automatic, this is
  `Representation.isQuotientOfCompactInductionOfIrreducible_of_isIrreducible`.

## References

* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique de la
  tour de Drinfeld*, Forum Math. Pi 11 (2023), e16, Proposition 1.19, p. 17.
-/

public section

open scoped MonoidAlgebra

universe u

namespace Representation

section Step

variable {A G V W : Type*} [Ring A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W] {H : Subgroup G}
  {τ : Representation A H W} {ρ : Representation A G V}

/-- Compact induction of the inclusion of a subrepresentation sends the identity-coset vector of
`x` to that of `x` in the ambient representation; so the image of `c-Ind_H^G S` under `f` contains
`f [1, x]` for `x ∈ S`. -/
private theorem apply_compactInductionUnit_mem_range [IsSmooth τ] (hH : IsOpen (H : Set G))
    (f : IntertwiningMap τ.compactInduction.toRepresentation ρ) {S : Subrepresentation τ} {x : W}
    (hx : x ∈ S) :
    f (compactInductionUnit hH x) ∈ (f.comp (compactInductionMap S.subtype)).range := by
  refine ⟨compactInductionUnit hH ⟨x, hx⟩, ?_⟩
  rw [IntertwiningMap.toLinearMap_apply, IntertwiningMap.comp_apply,
    compactInductionMap_compactInductionUnit, Subrepresentation.coe_subtype]

/-- **Compact induction and subquotients.** Let `f : c-Ind_H^G τ → ρ` be an intertwiner, `H` open
and `τ` smooth. For a subrepresentation `S` of `τ` let `V_S` be the image of `c-Ind_H^G S` under
`f`. Then, for subrepresentations `S` and `T` of `τ`, the quotient of `V_T` by `V_S ⊓ V_T` is a
quotient of `c-Ind_H^G (T ⧸ (S ⊓ T))`. -/
theorem IntertwiningMap.exists_compactInduction_quotient_surjective [IsSmooth τ]
    (hH : IsOpen (H : Set G)) (f : IntertwiningMap τ.compactInduction.toRepresentation ρ)
    (S T : Subrepresentation τ) :
    ∃ g : IntertwiningMap (S.comap T.subtype).quotient.compactInduction.toRepresentation
        ((f.comp (compactInductionMap S.subtype)).range.comap
          (f.comp (compactInductionMap T.subtype)).range.subtype).quotient,
      Function.Surjective g := by
  let VS := (f.comp (compactInductionMap S.subtype)).range
  let fT := f.comp (compactInductionMap T.subtype)
  -- The surjection `m : c-Ind T → V_T ⧸ (V_S ⊓ V_T)`.
  let r := fT.codRestrict fT.range fun v ↦ ⟨v, rfl⟩
  let m := (VS.comap fT.range.subtype).mkQ.comp r
  have hm : Function.Surjective m := by
    refine (Subrepresentation.mkQ_surjective _).comp ?_
    rintro ⟨_, v, rfl⟩
    exact ⟨v, Subtype.ext (fT.codRestrict_apply_coe _ _ v)⟩
  -- Its restriction to `T`, embedded by identity-coset vectors, vanishes on `S ⊓ T`.
  let φ := (m.res H.subtype).comp (compactInductionUnit hH)
  have hφ_apply (x) : φ x = m (compactInductionUnit hH x) := by simp [φ]
  have hφ : (S.comap T.subtype).toSubmodule ≤ LinearMap.ker φ.toLinearMap := fun x hx ↦ by
    have hr : (r (compactInductionUnit hH x) : V) = f (compactInductionUnit hH (x : W)) :=
      (fT.codRestrict_apply_coe _ _ _).trans <| by
        simp only [fT, IntertwiningMap.comp_apply, compactInductionMap_compactInductionUnit,
          Subrepresentation.coe_subtype]
    refine (hφ_apply x).trans ((Subrepresentation.mkQ_comap_subtype_eq_zero_iff _).2 (hr ▸ ?_))
    exact apply_compactInductionUnit_mem_range hH f (by simpa using hx)
  let ψ := (S.comap T.subtype).liftQ φ hφ
  have h : (ψ.compactInductionLift hH).comp (compactInductionMap (S.comap T.subtype).mkQ) = m := by
    rw [← IntertwiningMap.compactInductionLift_comp_compactInductionMap,
      Subrepresentation.liftQ_comp_mkQ]
    exact (φ.compactInductionLift_unique hH fun x hx ↦ by
      rw [hφ_apply, compactInductionUnit_apply hH x hx]).symm
  refine ⟨ψ.compactInductionLift hH, .of_comp (g := compactInductionMap (S.comap T.subtype).mkQ) ?_⟩
  rw [← h] at hm
  exact hm

end Step

section Predicate

variable {A : Type u} {G V V' : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommMonoid V] [AddCommMonoid V']

section CommSemiring

variable [CommSemiring A] [Module A V] [Module A V'] {σ : Representation A G V}
  {σ' : Representation A G V'} {K : Subgroup G}

/-- `σ.IsQuotientOfCompactInductionOfIrreducible K` means that `σ` is a quotient of the compact
induction `c-Ind_K^G W` of an irreducible smooth representation `W` of `K`, irreducible meaning that
`W` is nonzero and has no proper nonzero subrepresentations. The module of `W` is taken in the
universe of `A`; for compact `K` this is no restriction
(`Representation.IntertwiningMap.isQuotientOfCompactInductionOfIrreducible_of_compactSpace`). -/
def IsQuotientOfCompactInductionOfIrreducible (σ : Representation A G V) (K : Subgroup G) : Prop :=
  ∃ W : TauCeti.SmoothRep.{u} A K, IsSimpleOrder (Subrepresentation W.obj.ρ) ∧
    ∃ f : IntertwiningMap W.obj.ρ.compactInduction.toRepresentation σ, Function.Surjective f

theorem isQuotientOfCompactInductionOfIrreducible_iff :
    σ.IsQuotientOfCompactInductionOfIrreducible K ↔
      ∃ W : TauCeti.SmoothRep.{u} A K, IsSimpleOrder (Subrepresentation W.obj.ρ) ∧
        ∃ f : IntertwiningMap W.obj.ρ.compactInduction.toRepresentation σ, Function.Surjective f :=
  Iff.rfl

namespace IsQuotientOfCompactInductionOfIrreducible

/-- A quotient of a quotient of `c-Ind_K^G W` is a quotient of `c-Ind_K^G W`. -/
theorem of_surjective (h : σ.IsQuotientOfCompactInductionOfIrreducible K)
    (f : IntertwiningMap σ σ') (hf : Function.Surjective f) :
    σ'.IsQuotientOfCompactInductionOfIrreducible K := by
  obtain ⟨W, hW, g, hg⟩ := h
  exact ⟨W, hW, f.comp g, hf.comp hg⟩

/-- A quotient of a compact induction is smooth. -/
theorem isSmooth (h : σ.IsQuotientOfCompactInductionOfIrreducible K) : IsSmooth σ := by
  obtain ⟨_, -, g, hg⟩ := h
  exact IsSmooth.of_surjective g hg

/-- A quotient of the compact induction from an open subgroup of an irreducible smooth
representation is finitely generated over `A[G]`. -/
theorem finite_asModule {K : OpenSubgroup G}
    (h : σ.IsQuotientOfCompactInductionOfIrreducible (K : Subgroup G)) :
    Module.Finite A[G] σ.asModule := by
  obtain ⟨W, _, g, hg⟩ := h
  have := W.obj.ρ.finite_asModule_of_isSimpleOrder
  have := finite_asModule_compactInduction K.isOpen W.obj.ρ
  exact finite_asModule_of_surjective g hg

end IsQuotientOfCompactInductionOfIrreducible

end CommSemiring

section CommRing

variable {W : Type*} [CommRing A] [Module A V] [AddCommGroup W] [Module A W]
  {σ : Representation A G V} {K : Subgroup G} {τ : Representation A K W}

/-- Over a nonzero ring, the zero representation is a quotient of the compact induction of an
irreducible smooth representation, for instance of the trivial action on a simple quotient of
`A`. -/
theorem IsQuotientOfCompactInductionOfIrreducible.of_subsingleton [Nontrivial A] [Subsingleton V]
    (σ : Representation A G V) (K : Subgroup G) :
    σ.IsQuotientOfCompactInductionOfIrreducible K := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal A
  have : IsSimpleModule A (A ⧸ I) := isSimpleModule_iff_isCoatom.2 hI.out
  have := IsSimpleModule.nontrivial A (A ⧸ I)
  exact ⟨TauCeti.SmoothRep.of (trivial A K (A ⧸ I)),
    ⟨fun S ↦ (eq_bot_or_eq_top S.toSubmodule).imp
      (fun h ↦ Subrepresentation.toSubmodule_injective
        (h.trans Subrepresentation.toSubmodule_bot.symm))
      (fun h ↦ Subrepresentation.toSubmodule_injective
        (h.trans Subrepresentation.toSubmodule_top.symm))⟩, 0, fun v ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- For `τ` irreducible, either `τ` is smooth or it has no nonzero smooth vector. In the second case
`c-Ind_K^G τ` is zero, and so is each quotient `σ` of it. -/
private theorem isSmooth_or_isQuotientOfCompactInductionOfIrreducible
    [IsSimpleOrder (Subrepresentation τ)]
    (f : IntertwiningMap τ.compactInduction.toRepresentation σ) (hf : Function.Surjective f) :
    IsSmooth τ ∨ σ.IsQuotientOfCompactInductionOfIrreducible K := by
  refine (eq_bot_or_eq_top τ.smoothVectors).symm.imp smoothVectors_eq_top_iff.1 fun h ↦ ?_
  have hs := hf.comp (compactInductionMap_subtype_surjective h.le)
  have : Subsingleton V := subsingleton_of_forall_eq 0 fun v ↦
    (Subrepresentation.mem_bot (ρ := σ)).1 <| by
      rw [← f.range_comp_compactInductionMap_bot]
      exact hs v
  -- The module of `τ` is nonzero, so `A` is.
  have : Nontrivial W := not_subsingleton_iff_nontrivial.1 fun _ ↦
    bot_ne_top (α := Subrepresentation τ)
      (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  have := Module.nontrivial A W
  exact .of_subsingleton σ K

/-- **Introduction rule**: a quotient of `c-Ind_K^G τ` with `τ` irreducible satisfies
`Representation.IsQuotientOfCompactInductionOfIrreducible` as soon as the module of `τ` is small
relative to the universe of `A`. The representation `τ` need not be smooth: if it is not, its
compact induction is zero. -/
theorem IntertwiningMap.isQuotientOfCompactInductionOfIrreducible_of_surjective [Small.{u} W]
    [IsSimpleOrder (Subrepresentation τ)]
    (f : IntertwiningMap τ.compactInduction.toRepresentation σ) (hf : Function.Surjective f) :
    σ.IsQuotientOfCompactInductionOfIrreducible K := by
  obtain _ | h := isSmooth_or_isQuotientOfCompactInductionOfIrreducible f hf
  · let e := τ.transportEquiv (Shrink.linearEquiv A W).symm
    have : IsSmooth (τ.transport (Shrink.linearEquiv A W).symm) := e.isSmooth_iff.1 inferInstance
    refine ⟨TauCeti.SmoothRep.of (τ.transport (Shrink.linearEquiv A W).symm), ?_,
      f.comp (compactInductionMap e.symm.toIntertwiningMap), hf.comp fun v ↦
        ⟨compactInductionMap e.toIntertwiningMap v,
          Subtype.ext (Subtype.ext (funext fun x ↦ by simp))⟩⟩
    exact (Subrepresentation.subrepresentationSubmoduleOrderIso.trans
      ((Submodule.orderIsoMapComap (TauCeti.Representation.asModuleLinearEquivOfEquiv e.symm)).trans
        Subrepresentation.subrepresentationSubmoduleOrderIso.symm)).isSimpleOrder
  · exact h

/-- **Introduction rule for compact `K`**: a quotient of `c-Ind_K^G τ` with `τ` irreducible
satisfies `Representation.IsQuotientOfCompactInductionOfIrreducible`, whatever the universe of the
module of `τ`. -/
theorem IntertwiningMap.isQuotientOfCompactInductionOfIrreducible_of_compactSpace [CompactSpace K]
    [IsSimpleOrder (Subrepresentation τ)]
    (f : IntertwiningMap τ.compactInduction.toRepresentation σ) (hf : Function.Surjective f) :
    σ.IsQuotientOfCompactInductionOfIrreducible K := by
  obtain _ | h := isSmooth_or_isQuotientOfCompactInductionOfIrreducible f hf
  · have : SeparatelyContinuousMul K := K.toSubmonoid.separatelyContinuousMul
    have := finite_of_isSimpleOrder_of_compactSpace τ
    have : Small.{u} W := Module.Finite.small A W
    exact f.isQuotientOfCompactInductionOfIrreducible_of_surjective hf
  · exact h

end CommRing

end Predicate

section Filtration

variable {A : Type u} {G V W : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module A V] [AddCommGroup W]
  [Module A W] {ρ : Representation A G V} {K : OpenSubgroup G}

/-- **Filtering a quotient of a compact induction.** If `K` is an open subgroup and `τ` is a
representation of `K` of finite length, on a module which is small relative to the universe of `A`,
every quotient of `c-Ind_K^G τ` has a finite filtration whose graded pieces are quotients of compact
inductions from `K` of irreducible smooth representations. The module of `τ` need not have finite
length over `A`. -/
theorem exists_relSeries_of_compactInduction_surjective [Small.{u} W]
    {τ : Representation A (K : Subgroup G) W} (hW : IsFiniteLength A[(K : Subgroup G)] τ.asModule)
    (f : IntertwiningMap τ.compactInduction.toRepresentation ρ) (hf : Function.Surjective f) :
    ∃ s : RelSeries {(S, T) : Subrepresentation ρ × Subrepresentation ρ | S ≤ T ∧
        (S.comap T.subtype).quotient.IsQuotientOfCompactInductionOfIrreducible (K : Subgroup G)},
      s.head = ⊥ ∧ s.last = ⊤ := by
  -- Replace `τ` by its smooth vectors, which have the same compact induction.
  let τ' := τ.smoothVectors.toRepresentation
  let f' : IntertwiningMap τ'.compactInduction.toRepresentation ρ :=
    f.comp (compactInductionMap τ.smoothVectors.subtype)
  have hf' : Function.Surjective f' := hf.comp (compactInductionMap_subtype_surjective le_rfl)
  have hW' : IsFiniteLength A[(K : Subgroup G)] τ'.asModule :=
    τ.smoothVectors.asModuleEquivAsSubmodule.symm.isFiniteLength
      (hW.of_injective τ.smoothVectors.asSubmodule.subtype_injective)
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.1 hW'
  have hmono := (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := τ')).strictMono
  have := hmono.wellFoundedLT
  have := hmono.wellFoundedGT
  obtain ⟨a, h0, n, hn, ha⟩ :=
    exists_covBy_seq_of_wellFoundedLT_wellFoundedGT (Subrepresentation τ')
  let F (i : ℕ) : Subrepresentation ρ := (f'.comp (compactInductionMap (a i).subtype)).range
  have hF0 : F 0 = ⊥ := by
    simp only [F]
    rw [h0.eq_bot, f'.range_comp_compactInductionMap_bot]
  have hFn : F n = ⊤ := by
    simp only [F]
    rw [hn.eq_top, f'.range_comp_compactInductionMap_top]
    exact f'.surjective_iff_range_eq_top.1 hf'
  refine ⟨⟨n, fun i ↦ F i, fun i ↦
    ⟨f'.range_comp_compactInductionMap_mono (ha i i.isLt).le, ?_⟩⟩, ?_, ?_⟩
  · have := Subrepresentation.isSimpleOrder_quotient_comap_subtype_of_covBy (ha i i.isLt)
    obtain ⟨g, hg⟩ := f'.exists_compactInduction_quotient_surjective K.isOpen (a i) (a (i + 1))
    have := small_of_surjective ((a i).comap (a (i + 1)).subtype).mkQ_surjective
    exact g.isQuotientOfCompactInductionOfIrreducible_of_surjective hg
  · simp only [RelSeries.head, Fin.val_zero, hF0]
  · simp only [RelSeries.last, Fin.val_last, hFn]

/-- **Finite generation from a filtration.** A representation with a finite filtration whose graded
pieces are quotients of compact inductions, from an open subgroup, of irreducible smooth
representations is finitely generated over `A[G]`. -/
theorem finite_asModule_of_relSeries
    (s : RelSeries {(S, T) : Subrepresentation ρ × Subrepresentation ρ | S ≤ T ∧
      (S.comap T.subtype).quotient.IsQuotientOfCompactInductionOfIrreducible (K : Subgroup G)})
    (h0 : s.head = ⊥) (h1 : s.last = ⊤) : Module.Finite A[G] ρ.asModule := by
  have key (i : Fin (s.length + 1)) : Module.Finite A[G] (s i).toRepresentation.asModule := by
    induction i using Fin.induction with
    | zero =>
      rw [s.apply_zero, h0]
      have : Subsingleton (⊥ : Subrepresentation ρ).toSubmodule := by
        rw [Subrepresentation.toSubmodule_bot]
        infer_instance
      have := (⊥ : Subrepresentation ρ).toRepresentation.asModuleEquiv.toEquiv.subsingleton
      infer_instance
    | succ i ih =>
      obtain ⟨hle, hq⟩ := s.step i
      let S := (s i.castSucc).comap (s i.succ).subtype
      let j := (s i.castSucc).subtype.codRestrict (s i.succ) fun x ↦ by
        simpa only [Subrepresentation.coe_subtype] using
          Subrepresentation.toSubmodule_le_toSubmodule.2 hle x.property
      have hj (x) : (j x : V) = x := by simp [j]
      have hex : Function.Exact j S.mkQ := fun y ↦
        (Subrepresentation.mkQ_comap_subtype_eq_zero_iff y).trans
          ⟨fun hy ↦ ⟨⟨y, hy⟩, Subtype.ext (hj _)⟩, by
            rintro ⟨x, rfl⟩
            exact (hj x).symm ▸ x.property⟩
      have := hq.finite_asModule
      exact finite_asModule_of_exact (f := j) hex S.mkQ_surjective
  have := key (Fin.last _)
  exact finite_asModule_of_surjective (s (Fin.last _)).subtype
    ((Subrepresentation.subtype_surjective_iff _).2 (s.apply_last.trans h1))

/-- **Smooth representations of finite type are filtered by quotients of compact inductions of
irreducible representations.** Let `K` be a compact open subgroup of `G` and `ρ` a smooth
representation whose finitely generated `A`-submodules have finite length. Then `ρ` is finitely
generated over `A[G]` if and only if it has a finite filtration `0 = V₀ ≤ ⋯ ≤ V_r = ρ` by
subrepresentations with each `V_{i+1} ⧸ V_i` a quotient of `c-Ind_K^G W_i`, for `W_i` an irreducible
smooth representation of `K`. See Colmez–Dospinescu–Nizioł (2023), Proposition 1.19, p. 17. -/
theorem finite_asModule_iff_exists_relSeries [IsSmooth ρ] (hK : IsCompact (K : Set G))
    (hfl : ∀ S : Submodule A V, S.FG → IsFiniteLength A S) :
    Module.Finite A[G] ρ.asModule ↔
      ∃ s : RelSeries {(S, T) : Subrepresentation ρ × Subrepresentation ρ | S ≤ T ∧
          (S.comap T.subtype).quotient.IsQuotientOfCompactInductionOfIrreducible (K : Subgroup G)},
        s.head = ⊥ ∧ s.last = ⊤ := by
  refine ⟨fun _ ↦ ?_, fun ⟨s, h0, h1⟩ ↦ finite_asModule_of_relSeries s h0 h1⟩
  obtain ⟨S, hS, hf⟩ :=
    OpenSubgroup.exists_subrepresentation_compactInductionLift_surjective (ρ := ρ) K hK
  have : Small.{u} S.toSubmodule := Module.Finite.small A _
  -- Finite length over `A` implies finite length over `A[K]`.
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.1
    (S.toRepresentation.asModuleEquiv.symm.isFiniteLength
      (hfl S.toSubmodule (Module.Finite.iff_fg.1 hS)))
  exact exists_relSeries_of_compactInduction_surjective
    (isFiniteLength_iff_isNoetherian_isArtinian.2
      ⟨isNoetherian_of_tower A inferInstance, isArtinian_of_tower A inferInstance⟩) _ hf

/-- **An irreducible smooth representation is a quotient of the compact induction of an irreducible
representation** of any given compact open subgroup `K`, provided its finitely generated
`A`-submodules have finite length. -/
theorem isQuotientOfCompactInductionOfIrreducible_of_isSimpleOrder [IsSmooth ρ]
    [IsSimpleOrder (Subrepresentation ρ)] (hK : IsCompact (K : Set G))
    (hfl : ∀ S : Submodule A V, S.FG → IsFiniteLength A S) :
    ρ.IsQuotientOfCompactInductionOfIrreducible (K : Subgroup G) := by
  obtain ⟨s, h0, h1⟩ := (finite_asModule_iff_exists_relSeries hK hfl).1
    (finite_asModule_of_isSimpleOrder ρ)
  -- Some step of the filtration goes from `⊥` to `⊤`.
  obtain ⟨i, hi, hi'⟩ : ∃ i : Fin s.length, s i.castSucc = ⊥ ∧ s i.succ = ⊤ := by
    by_contra! h
    have key (i : Fin (s.length + 1)) : s i = ⊥ := by
      induction i using Fin.induction with
      | zero => exact s.apply_zero.trans h0
      | succ i ih => exact (eq_bot_or_eq_top _).resolve_right (h i ih)
    exact bot_ne_top ((key (Fin.last _)).symm.trans (s.apply_last.trans h1))
  have hq := (s.step i).2
  let S := (s i.castSucc).comap (s i.succ).subtype
  have hS : S = (s i.succ).subtype.ker := by
    rw [← Subrepresentation.comap_bot, ← hi]
  exact hq.of_surjective _
    (S.liftQ_surjective _ hS.le ((Subrepresentation.subtype_surjective_iff _).2 hi'))

end Filtration

section Field

variable {k : Type u} {G V : Type*} [Field k] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {K : OpenSubgroup G}

/-- **Filtration by compact inductions of irreducible representations, over a field.** For a compact
open subgroup `K` of `G`, a smooth representation over a field `k` is finitely generated over `k[G]`
if and only if it has a finite filtration by subrepresentations whose graded pieces are quotients of
compact inductions `c-Ind_K^G W_i` of irreducible smooth representations `W_i` of `K`.
See Colmez–Dospinescu–Nizioł (2023), Proposition 1.19, p. 17. -/
theorem finite_asModule_iff_exists_relSeries_of_field [IsSmooth ρ] (hK : IsCompact (K : Set G)) :
    Module.Finite k[G] ρ.asModule ↔
      ∃ s : RelSeries {(S, T) : Subrepresentation ρ × Subrepresentation ρ | S ≤ T ∧
          (S.comap T.subtype).quotient.IsQuotientOfCompactInductionOfIrreducible (K : Subgroup G)},
        s.head = ⊥ ∧ s.last = ⊤ :=
  finite_asModule_iff_exists_relSeries hK fun S hS ↦
    have : Module.Finite k S := Module.Finite.iff_fg.2 hS
    TauCeti.isFiniteLength_of_finite k S

/-- **An irreducible smooth representation over a field is a quotient of `c-Ind_K^G W`** for an
irreducible smooth representation `W` of any given compact open subgroup `K`. -/
theorem isQuotientOfCompactInductionOfIrreducible_of_isIrreducible [IsSmooth ρ] [ρ.IsIrreducible]
    (hK : IsCompact (K : Set G)) :
    ρ.IsQuotientOfCompactInductionOfIrreducible (K : Subgroup G) :=
  isQuotientOfCompactInductionOfIrreducible_of_isSimpleOrder hK fun S hS ↦
    have : Module.Finite k S := Module.Finite.iff_fg.2 hS
    TauCeti.isFiniteLength_of_finite k S

end Field

end Representation
