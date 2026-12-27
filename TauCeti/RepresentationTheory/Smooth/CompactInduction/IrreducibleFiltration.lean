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
`c-Ind_K^G S → c-Ind_K^G W → ρ`. For `S, T ≤ W`, the quotient of `V_T` by the vectors that lie in
`V_S` is a quotient of `c-Ind_K^G (T ⧸ S)`
(`Representation.IntertwiningMap.exists_compactInduction_quotient_surjective`).

Irreducibility over a commutative ring is stated as `IsSimpleOrder (Subrepresentation σ)`, which
over a field is `Representation.IsIrreducible σ`.

## Main definitions

* `Representation.IsQuotientOfIrreducibleCompactInduction σ K`: `σ` is a quotient of `c-Ind_K^G W`
  for an irreducible smooth representation `W` of `K`.

## Main results

* `Representation.finite_asModule_iff_exists_relSeries`: a smooth representation whose finitely
  generated submodules have finite length is finitely generated over `A[G]` exactly when it has a
  finite filtration with graded pieces quotients of compact inductions from `K` of irreducible
  smooth representations.
  Its two directions are `Representation.exists_relSeries_of_compactInduction_surjective`, for any
  quotient of the compact induction of a finite-length representation of `K`, and
  `Representation.finite_asModule_of_relSeries`.
* `Representation.finite_asModule_iff_exists_relSeries_of_field`: the same over a field, without
  the hypothesis on submodules.
* `Representation.isQuotientOfIrreducibleCompactInduction_of_isSimpleOrder`: an irreducible smooth
  representation is itself a quotient of such a compact induction; over a field this is
  `Representation.isQuotientOfIrreducibleCompactInduction_of_isIrreducible`.

## References

* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique de la
  tour de Drinfeld*, Forum Math. Pi 11 (2023), e16, Proposition 1.19, p. 17.
-/

public section

open scoped MonoidAlgebra

universe u

namespace Representation

section Step

variable {A G V W : Type*} [CommRing A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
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
quotient of `c-Ind_H^G (T ⧸ S ⊓ T)`. -/
theorem IntertwiningMap.exists_compactInduction_quotient_surjective [IsSmooth τ]
    (hH : IsOpen (H : Set G)) (f : IntertwiningMap τ.compactInduction.toRepresentation ρ)
    (S T : Subrepresentation τ) :
    ∃ g : IntertwiningMap (S.comap T.subtype).quotient.compactInduction.toRepresentation
        ((f.comp (compactInductionMap S.subtype)).range.comap
          (f.comp (compactInductionMap T.subtype)).range.subtype).quotient,
      Function.Surjective g := by
  let VS := (f.comp (compactInductionMap S.subtype)).range
  let fT := f.comp (compactInductionMap T.subtype)
  -- The surjection `m : c-Ind T → V_T ⧸ V_S`.
  let r := fT.codRestrict fT.range fun v ↦ ⟨v, rfl⟩
  have hr (v) : (r v : V) = f (compactInductionMap T.subtype v) :=
    (fT.codRestrict_apply_coe _ _ v).trans (IntertwiningMap.comp_apply _ _ _ _ _ v)
  let m := (VS.comap fT.range.subtype).mkQ.comp r
  have hm : Function.Surjective m := by
    refine (Subrepresentation.mkQ_surjective _).comp ?_
    rintro ⟨_, v, rfl⟩
    exact ⟨v, Subtype.ext (fT.codRestrict_apply_coe _ _ v)⟩
  -- Its restriction to `T`, embedded by identity-coset vectors, vanishes on `S ⊓ T`.
  let φ := (m.res H.subtype).comp (compactInductionUnit hH)
  have hφ : S.comap T.subtype ≤ φ.ker := fun x hx ↦ by
    rw [Subrepresentation.mem_comap, Subrepresentation.coe_subtype] at hx
    rw [IntertwiningMap.mem_ker, IntertwiningMap.comp_apply, IntertwiningMap.coe_res,
      IntertwiningMap.comp_apply, Subrepresentation.coe_mkQ, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Subrepresentation.mem_toSubmodule,
      Subrepresentation.mem_comap, Subrepresentation.coe_subtype,
      hr, compactInductionMap_compactInductionUnit, Subrepresentation.coe_subtype]
    exact apply_compactInductionUnit_mem_range hH f hx
  let ψ := (S.comap T.subtype).liftQ φ hφ
  have h : (ψ.compactInductionLift hH).comp (compactInductionMap (S.comap T.subtype).mkQ) = m := by
    refine IntertwiningMap.compactInduction_ext hH fun x hx ↦ ?_
    rw [← compactInductionUnit_apply, IntertwiningMap.comp_apply,
      compactInductionMap_compactInductionUnit, compactInductionLift_apply_compactInductionUnit,
      Subrepresentation.coe_mkQ, Submodule.mkQ_apply, Subrepresentation.liftQ_apply_mk,
      IntertwiningMap.comp_apply, IntertwiningMap.coe_res]
  refine ⟨ψ.compactInductionLift hH, fun y ↦ ?_⟩
  obtain ⟨z, hz⟩ := hm y
  exact ⟨compactInductionMap (S.comap T.subtype).mkQ z, by
    rw [← hz, ← h, IntertwiningMap.comp_apply]⟩

end Step

section Predicate

variable {A : Type u} {G V V' : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module A V] [AddCommGroup V']
  [Module A V'] {σ : Representation A G V} {σ' : Representation A G V'} {K : Subgroup G}

/-- `σ.IsQuotientOfIrreducibleCompactInduction K` means that `σ` is a quotient of the compact
induction `c-Ind_K^G W` of an irreducible smooth representation `W` of `K`, irreducibility being
the absence of proper nonzero subrepresentations. The module of `W` is taken in the universe of
`A`; for compact `K` this is no restriction
(`Representation.isQuotientOfIrreducibleCompactInduction_of_surjective`). -/
def IsQuotientOfIrreducibleCompactInduction (σ : Representation A G V) (K : Subgroup G) : Prop :=
  ∃ W : TauCeti.SmoothRep.{u} A K, IsSimpleOrder (Subrepresentation W.obj.ρ) ∧
    ∃ f : IntertwiningMap W.obj.ρ.compactInduction.toRepresentation σ, Function.Surjective f

theorem isQuotientOfIrreducibleCompactInduction_iff :
    σ.IsQuotientOfIrreducibleCompactInduction K ↔
      ∃ W : TauCeti.SmoothRep.{u} A K, IsSimpleOrder (Subrepresentation W.obj.ρ) ∧
        ∃ f : IntertwiningMap W.obj.ρ.compactInduction.toRepresentation σ, Function.Surjective f :=
  Iff.rfl

namespace IsQuotientOfIrreducibleCompactInduction

/-- A quotient of a quotient of `c-Ind_K^G W` is a quotient of `c-Ind_K^G W`. -/
theorem of_surjective (h : σ.IsQuotientOfIrreducibleCompactInduction K)
    (f : IntertwiningMap σ σ') (hf : Function.Surjective f) :
    σ'.IsQuotientOfIrreducibleCompactInduction K := by
  obtain ⟨W, hW, g, hg⟩ := h
  exact ⟨W, hW, f.comp g, hf.comp hg⟩

/-- A quotient of a compact induction is smooth. -/
theorem isSmooth (h : σ.IsQuotientOfIrreducibleCompactInduction K) : IsSmooth σ := by
  obtain ⟨_, -, g, hg⟩ := h
  exact IsSmooth.of_surjective g hg

end IsQuotientOfIrreducibleCompactInduction

/-- A quotient of a compact induction from a compact open subgroup of an irreducible smooth
representation is finitely generated over `A[G]`. -/
theorem IsQuotientOfIrreducibleCompactInduction.finite_asModule {K : OpenSubgroup G}
    (hK : IsCompact (K : Set G))
    (h : σ.IsQuotientOfIrreducibleCompactInduction (K : Subgroup G)) :
    Module.Finite A[G] σ.asModule := by
  have : CompactSpace (K : Subgroup G) := isCompact_iff_compactSpace.1 hK
  have : SeparatelyContinuousMul (K : Subgroup G) :=
    (K : Subgroup G).toSubmonoid.separatelyContinuousMul
  obtain ⟨W, _, g, hg⟩ := h
  have := finite_of_isSimpleOrder_of_compactSpace W.obj.ρ
  have := finite_asModule_compactInduction K.isOpen W.obj.ρ
  exact finite_asModule_of_surjective g hg

/-- **Introduction rule in any universe**: for compact `K`, a quotient of `c-Ind_K^G τ` with `τ`
irreducible and smooth satisfies `Representation.IsQuotientOfIrreducibleCompactInduction`, whatever
the universe of the module of `τ`. -/
theorem isQuotientOfIrreducibleCompactInduction_of_surjective [CompactSpace K] {W : Type*}
    [AddCommGroup W] [Module A W] {τ : Representation A K W} [IsSmooth τ]
    [IsSimpleOrder (Subrepresentation τ)]
    (f : IntertwiningMap τ.compactInduction.toRepresentation σ) (hf : Function.Surjective f) :
    σ.IsQuotientOfIrreducibleCompactInduction K := by
  have : SeparatelyContinuousMul K := K.toSubmonoid.separatelyContinuousMul
  have := finite_of_isSimpleOrder_of_compactSpace τ
  have : Small.{u} W := Module.Finite.small A W
  let e := τ.transportEquiv (Shrink.linearEquiv A W).symm
  have : IsSmooth (τ.transport (Shrink.linearEquiv A W).symm) := e.isSmooth_iff.1 inferInstance
  refine ⟨TauCeti.SmoothRep.of (τ.transport (Shrink.linearEquiv A W).symm), ?_,
    f.comp (compactInductionMap e.symm.toIntertwiningMap), hf.comp fun v ↦
      ⟨compactInductionMap e.toIntertwiningMap v,
        Subtype.ext (Subtype.ext (funext fun x ↦ by simp))⟩⟩
  exact (Subrepresentation.subrepresentationSubmoduleOrderIso.trans
    ((Submodule.orderIsoMapComap (TauCeti.Representation.asModuleLinearEquivOfEquiv e.symm)).trans
      Subrepresentation.subrepresentationSubmoduleOrderIso.symm)).isSimpleOrder

end Predicate

section Filtration

variable {A : Type u} {G V W : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module A V] [AddCommGroup W]
  [Module A W] {ρ : Representation A G V} {K : OpenSubgroup G}

/-- The image of the compact induction of a subrepresentation grows with the subrepresentation. -/
private theorem range_comp_compactInductionMap_mono {H : Subgroup G} {τ : Representation A H W}
    (f : IntertwiningMap τ.compactInduction.toRepresentation ρ) {S T : Subrepresentation τ}
    (h : S ≤ T) : (f.comp (compactInductionMap S.subtype)).range ≤
      (f.comp (compactInductionMap T.subtype)).range := by
  rintro _ ⟨v, rfl⟩
  refine ⟨compactInductionMap (S.subtype.codRestrict T fun x ↦ by
    simpa only [Subrepresentation.coe_subtype] using! h x.property) v, ?_⟩
  simp only [IntertwiningMap.toLinearMap_apply, IntertwiningMap.comp_apply]
  congr 1
  exact Subtype.ext (Subtype.ext (funext fun x ↦ by simp))

/-- Compact induction of the zero subrepresentation has zero image. -/
private theorem range_comp_compactInductionMap_bot {H : Subgroup G} {τ : Representation A H W}
    (f : IntertwiningMap τ.compactInduction.toRepresentation ρ) :
    (f.comp (compactInductionMap (⊥ : Subrepresentation τ).subtype)).range = ⊥ := by
  refine eq_bot_iff.2 ?_
  rintro _ ⟨v, rfl⟩
  have hv : v = 0 := Subtype.ext (Subtype.ext (funext fun x ↦
    Subtype.ext ((Submodule.mem_bot A).1 (v.val.val x).property)))
  rw [hv, map_zero]
  exact (⊥ : Subrepresentation ρ).toSubmodule.zero_mem

/-- Compact induction of the whole representation has the same image. -/
private theorem range_comp_compactInductionMap_top {H : Subgroup G} {τ : Representation A H W}
    (f : IntertwiningMap τ.compactInduction.toRepresentation ρ) (hf : Function.Surjective f) :
    (f.comp (compactInductionMap (⊤ : Subrepresentation τ).subtype)).range = ⊤ := by
  refine eq_top_iff.2 fun y _ ↦ ?_
  obtain ⟨v, rfl⟩ := hf y
  let i : IntertwiningMap τ (⊤ : Subrepresentation τ).toRepresentation :=
    (IntertwiningMap.id τ).codRestrict ⊤ fun _ ↦ Submodule.mem_top
  refine ⟨compactInductionMap i v, ?_⟩
  simp only [IntertwiningMap.toLinearMap_apply, IntertwiningMap.comp_apply]
  congr 1
  refine Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
  rw [compactInductionMap_apply_apply, compactInductionMap_apply_apply,
    Subrepresentation.coe_subtype]
  exact (IntertwiningMap.id τ).codRestrict_apply_coe _ _ _

/-- **Filtering a quotient of a compact induction.** If `K` is a compact open subgroup and `τ` is a
smooth representation of `K` on an `A`-module of finite length, every quotient of `c-Ind_K^G τ` has
a finite filtration whose graded pieces are quotients of compact inductions from `K` of irreducible
smooth representations. -/
theorem exists_relSeries_of_compactInduction_surjective (hK : IsCompact (K : Set G))
    {τ : Representation A (K : Subgroup G) W} [IsSmooth τ] (hW : IsFiniteLength A W)
    (f : IntertwiningMap τ.compactInduction.toRepresentation ρ) (hf : Function.Surjective f) :
    ∃ s : RelSeries {(S, T) : Subrepresentation ρ × Subrepresentation ρ | S ≤ T ∧
        (S.comap T.subtype).quotient.IsQuotientOfIrreducibleCompactInduction (K : Subgroup G)},
      s.head = ⊥ ∧ s.last = ⊤ := by
  have : CompactSpace (K : Subgroup G) := isCompact_iff_compactSpace.1 hK
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.1 hW
  have hmono : StrictMono (Subrepresentation.toSubmodule : Subrepresentation τ → Submodule A W) :=
    Monotone.strictMono_of_injective (fun _ _ h ↦ h) Subrepresentation.toSubmodule_injective
  have := hmono.wellFoundedLT
  have := hmono.wellFoundedGT
  obtain ⟨a, h0, n, hn, ha⟩ :=
    exists_covBy_seq_of_wellFoundedLT_wellFoundedGT (Subrepresentation τ)
  refine ⟨⟨n, fun i ↦ (f.comp (compactInductionMap (a i).subtype)).range, fun i ↦
    ⟨range_comp_compactInductionMap_mono f (ha i i.isLt).le, ?_⟩⟩, ?_, ?_⟩
  · have := Subrepresentation.isSimpleOrder_quotient_comap_subtype_of_covBy (ha i i.isLt)
    obtain ⟨g, hg⟩ := f.exists_compactInduction_quotient_surjective K.isOpen (a i) (a (i + 1))
    exact isQuotientOfIrreducibleCompactInduction_of_surjective g hg
  · change (f.comp (compactInductionMap (a 0).subtype)).range = ⊥
    rw [h0.eq_bot, range_comp_compactInductionMap_bot]
  · change (f.comp (compactInductionMap (a n).subtype)).range = ⊤
    rw [hn.eq_top, range_comp_compactInductionMap_top f hf]

/-- **Finite generation from a filtration.** A representation with a finite filtration whose graded
pieces are quotients of compact inductions, from a compact open subgroup, of irreducible smooth
representations is finitely generated over `A[G]`. -/
theorem finite_asModule_of_relSeries (hK : IsCompact (K : Set G))
    (s : RelSeries {(S, T) : Subrepresentation ρ × Subrepresentation ρ | S ≤ T ∧
      (S.comap T.subtype).quotient.IsQuotientOfIrreducibleCompactInduction (K : Subgroup G)})
    (h0 : s.head = ⊥) (h1 : s.last = ⊤) : Module.Finite A[G] ρ.asModule := by
  have key (i : Fin (s.length + 1)) : Module.Finite A[G] (s i).toRepresentation.asModule := by
    induction i using Fin.induction with
    | zero =>
      have : Subsingleton (s 0) := by
        change Subsingleton s.head
        rw [h0]
        exact inferInstanceAs (Subsingleton (⊥ : Submodule A V))
      have : Subsingleton (s 0).toRepresentation.asModule := this
      infer_instance
    | succ i ih =>
      obtain ⟨hle, hq⟩ := s.step i
      let S := (s i.castSucc).comap (s i.succ).subtype
      let j₀ := (s i.castSucc).subtype.codRestrict (s i.succ) fun x ↦ by
        simpa only [Subrepresentation.coe_subtype] using! hle x.property
      have hj₀ (x) : (j₀ x : V) = x := by
        rw [IntertwiningMap.codRestrict_apply_coe, Subrepresentation.coe_subtype]
      let j := j₀.codRestrict S fun x ↦ Subrepresentation.mem_comap.2 (by
        rw [Subrepresentation.coe_subtype, hj₀]
        exact x.property)
      have : Module.Finite A[G] S.toRepresentation.asModule := by
        refine finite_asModule_of_surjective j fun x ↦ ?_
        have hx := Subrepresentation.mem_comap.1 x.property
        rw [Subrepresentation.coe_subtype] at hx
        exact ⟨⟨_, hx⟩, Subtype.ext ((j₀.codRestrict_apply_coe _ _ _).trans
          (Subtype.ext (hj₀ _)))⟩
      have := hq.finite_asModule hK
      exact finite_asModule_of_exact S.exact_subtype_mkQ S.mkQ_surjective
  have := key (Fin.last _)
  refine finite_asModule_of_surjective (s (Fin.last _)).subtype
    ((Subrepresentation.subtype_surjective_iff _).2 h1)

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
          (S.comap T.subtype).quotient.IsQuotientOfIrreducibleCompactInduction (K : Subgroup G)},
        s.head = ⊥ ∧ s.last = ⊤ := by
  refine ⟨fun _ ↦ ?_, fun ⟨s, h0, h1⟩ ↦ finite_asModule_of_relSeries hK s h0 h1⟩
  obtain ⟨S, hS, hf⟩ :=
    OpenSubgroup.exists_subrepresentation_compactInductionLift_surjective (ρ := ρ) K hK
  exact exists_relSeries_of_compactInduction_surjective hK
    (hfl S.toSubmodule (Module.Finite.iff_fg.1 hS)) _ hf

/-- **An irreducible smooth representation is a quotient of the compact induction of an irreducible
representation** of any given compact open subgroup `K`, provided its finitely generated
`A`-submodules have finite length. -/
theorem isQuotientOfIrreducibleCompactInduction_of_isSimpleOrder [IsSmooth ρ]
    [IsSimpleOrder (Subrepresentation ρ)] (hK : IsCompact (K : Set G))
    (hfl : ∀ S : Submodule A V, S.FG → IsFiniteLength A S) :
    ρ.IsQuotientOfIrreducibleCompactInduction (K : Subgroup G) := by
  obtain ⟨s, h0, h1⟩ := (finite_asModule_iff_exists_relSeries hK hfl).1
    (finite_asModule_of_isSimpleOrder ρ)
  -- Some step of the filtration goes from `⊥` to `⊤`.
  obtain ⟨i, hi, hi'⟩ : ∃ i : Fin s.length, s i.castSucc = ⊥ ∧ s i.succ = ⊤ := by
    by_contra! h
    have key (i : Fin (s.length + 1)) : s i = ⊥ := by
      induction i using Fin.induction with
      | zero => exact h0
      | succ i ih => exact (eq_bot_or_eq_top _).resolve_right (h i ih)
    exact bot_ne_top ((key (Fin.last _)).symm.trans h1)
  have hq := (s.step i).2
  let S := (s i.castSucc).comap (s i.succ).subtype
  have hS : S = (s i.succ).subtype.ker := by
    rw [← Subrepresentation.comap_bot, ← hi]
  refine hq.of_surjective (S.liftQ (s i.succ).subtype hS.le) fun y ↦ ?_
  obtain ⟨x, rfl⟩ := (Subrepresentation.subtype_surjective_iff _).2 hi' y
  exact ⟨S.mkQ x, by rw [S.coe_mkQ, Submodule.mkQ_apply, S.liftQ_apply_mk]⟩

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
          (S.comap T.subtype).quotient.IsQuotientOfIrreducibleCompactInduction (K : Subgroup G)},
        s.head = ⊥ ∧ s.last = ⊤ :=
  finite_asModule_iff_exists_relSeries hK fun S hS ↦
    have : Module.Finite k S := Module.Finite.iff_fg.2 hS
    isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, inferInstance⟩

/-- **An irreducible smooth representation over a field is a quotient of `c-Ind_K^G W`** for an
irreducible smooth representation `W` of any given compact open subgroup `K`. -/
theorem isQuotientOfIrreducibleCompactInduction_of_isIrreducible [IsSmooth ρ] [ρ.IsIrreducible]
    (hK : IsCompact (K : Set G)) :
    ρ.IsQuotientOfIrreducibleCompactInduction (K : Subgroup G) :=
  isQuotientOfIrreducibleCompactInduction_of_isSimpleOrder hK fun S hS ↦
    have : Module.Finite k S := Module.Finite.iff_fg.2 hS
    isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, inferInstance⟩

end Field

end Representation
