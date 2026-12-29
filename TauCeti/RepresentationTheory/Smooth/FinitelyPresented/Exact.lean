/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.FinitelyPresented
import TauCeti.RepresentationTheory.Smooth.CompactInduction.FiniteKernel
import TauCeti.RingTheory.Artinian.FiniteLength

/-!
# Exact sequences of finitely presented smooth representations

Let `G` be a topological group and `A` a commutative ring. A representation of `G` over `A` is
finitely presented in the smooth sense (`Representation.IsFinitelyPresented`) when it is the
cokernel of an intertwiner between compact inductions, from compact open subgroups, of smooth
representations of finite length. This file proves that finite presentation behaves under short
exact sequences `0 → ρ₁ → ρ → σ → 0` as finite presentation of modules does. Over a Noetherian
ring, a smooth extension `ρ` of finitely presented `ρ₁` and `σ` is finitely presented, and a
kernel of a surjection from a smooth representation of finite type onto a finitely presented one
is of finite type. Over any commutative ring, quotients of finitely presented representations by
subrepresentations of finite type are finitely presented. Over a Noetherian ring, for a group with
a compact open subgroup, finite direct sums of finitely presented representations are finitely
presented, by splitting off one summand at a time.

A compact induction `c-Ind_U^G τ` need not be projective, so the module-theoretic proofs do not
apply verbatim. They go through because a map out of `c-Ind_U^G τ` lifts along a surjection
after shrinking the inducing subgroup. For open subgroups `U' ≤ U` with `U` compact and a
surjection `π` from a representation `τ'` of `U'` on a finitely generated module onto the
restriction of `τ`, such that `ker π` is finitely generated (as it is over a Noetherian ring),
the intertwiner `c-Ind_{U'}^G τ' → c-Ind_U^G τ` sending the identity-coset vector `[1, w]` to
`[1, π w]` has a kernel of finite type
(`Representation.IntertwiningMap.finite_asModule_ker_of_apply_compactInductionUnit`). The kernel
statement then follows Schanuel's argument, as in `Module.FinitePresentation.fg_ker`, using the
description of finitely presented representations as quotients of one compact induction of finite
length by subrepresentations of finite type
(`Representation.isFinitelyPresented_iff_exists_surjective_finite_asModule_ker`).

## Main results

* `Representation.IsFinitelyPresented.finite_asModule_ker`: over a Noetherian ring, the kernel
  of a surjection from a smooth representation of finite type onto a finitely presented one is of
  finite type.
* `Representation.IsFinitelyPresented.of_surjective`: a quotient of a finitely presented
  representation by a subrepresentation of finite type is finitely presented.
* `Representation.IsFinitelyPresented.of_exact`: over a Noetherian ring, an extension of
  finitely presented representations that is smooth is finitely presented.
* `Representation.isFinitelyPresented_directSum`: over a Noetherian ring, for a group with a
  compact open subgroup, a finite direct sum of finitely presented representations is finitely
  presented.

## References

* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique de la
  tour de Drinfeld*, Forum Math. Pi 11 (2023), e16, §1.1.2, Proposition 1.2, p. 11.
* J. Shotton, *The category of finitely presented smooth mod p representations of GL₂(F)*,
  Documenta Mathematica 25 (2020), 143–157, Lemmas 2.6 and 2.7.
-/

public section

open scoped MonoidAlgebra

universe u v w

namespace Representation

section Lift

variable {A : Type u} {G : Type v} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {V M W : Type*} [AddCommGroup V] [Module A V] [AddCommGroup M]
  [Module A M] [AddCommGroup W] [Module A W] {ρ : Representation A G V}
  {σ : Representation A G M}

omit [SeparatelyContinuousMul G] in
/-- Inside an open subgroup `U`, finitely many smooth vectors of a representation of `U` and
of one of `G` are fixed by a common open subgroup `U' ≤ U`. -/
private theorem exists_openSubgroup_le_forall_fixed {U : OpenSubgroup G}
    {τ : Representation A (U : Subgroup G) W} [IsSmooth τ] [IsSmooth σ] {n : ℕ} (w : Fin n → W)
    (m : Fin n → M) :
    ∃ (U' : OpenSubgroup G) (hle : U' ≤ U), (∀ (g : (U' : Subgroup G)) i,
      τ (Subgroup.inclusion hle g) (w i) = w i) ∧ ∀ (g : (U' : Subgroup G)) i, σ g (m i) = m i := by
  let S : Subgroup G := (U : Subgroup G) ⊓ (⨅ i, (τ.stabilizer (w i)).map (U : Subgroup G).subtype)
    ⊓ ⨅ i, σ.stabilizer (m i)
  have hS : IsOpen (S : Set G) := by
    simp only [S, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (U.isOpen.inter (isOpen_iInter_of_finite fun i ↦
      U.isOpen.isOpenMap_subtypeVal _ (IsSmooth.isOpen_stabilizer (w i)))).inter
        (isOpen_iInter_of_finite fun i ↦ IsSmooth.isOpen_stabilizer (m i))
  have hle : (⟨S, hS⟩ : OpenSubgroup G) ≤ U := fun g hg ↦ hg.1.1
  refine ⟨⟨S, hS⟩, hle, fun g i ↦ ?_, fun g i ↦ Subgroup.mem_iInf.1 g.property.2 i⟩
  obtain ⟨u, hu, hug⟩ := Subgroup.mem_map.1 (Subgroup.mem_iInf.1 g.property.1.2 i)
  obtain rfl : u = Subgroup.inclusion hle g := Subtype.ext hug
  exact hu

/-- **Lifting along a surjection after shrinking the inducing subgroup.** Let `U` be a compact
open subgroup, `τ` a smooth representation of `U` on a finitely generated module over a
Noetherian ring, `p : c-Ind_U^G τ → ρ` an intertwiner, and `q : σ → ρ` a surjection from a
smooth representation. Then there are a compact induction `c-Ind_{U'}^G A^n` of a trivial free
module from an open subgroup `U' ≤ U`, a surjection `F` from it onto `c-Ind_U^G τ` with kernel of
finite type, and an intertwiner `T` into `σ` with `q ∘ T = p ∘ F`. This replaces the lifting
property of a projective module, which `c-Ind_U^G τ` need not be. -/
private theorem exists_lift [IsNoetherianRing A] {U : OpenSubgroup G} (hU : IsCompact (U : Set G))
    [Module.Finite A W] {τ : Representation A (U : Subgroup G) W} [IsSmooth τ] [IsSmooth σ]
    (p : IntertwiningMap τ.compactInduction.toRepresentation ρ) {q : IntertwiningMap σ ρ}
    (hq : Function.Surjective q) :
    ∃ (U' : OpenSubgroup G) (n : ℕ)
      (F : IntertwiningMap
        (trivial A (U' : Subgroup G) (Fin n → A)).compactInduction.toRepresentation
        τ.compactInduction.toRepresentation)
      (T : IntertwiningMap
        (trivial A (U' : Subgroup G) (Fin n → A)).compactInduction.toRepresentation σ),
      Function.Surjective F ∧ Module.Finite A[G] F.ker.toRepresentation.asModule ∧
        q.comp T = p.comp F := by
  -- Generators `w i` of `W`, lifts `m i` of their images, and `U' ≤ U` fixing all of them.
  obtain ⟨n, w, hw⟩ := Module.Finite.exists_fin (R := A) (M := W)
  let e := compactInductionUnit (τ := τ) U.isOpen
  choose m hm using fun i ↦ hq (p (e (w i)))
  obtain ⟨U', hle, hfixW, hfixM⟩ := exists_openSubgroup_le_forall_fixed (σ := σ) (τ := τ) w m
  have hfixW' (g : (U' : Subgroup G)) (v : W) : τ (Subgroup.inclusion hle g) v = v :=
    LinearMap.congr_fun (LinearMap.ext_on_range hw (f := τ (Subgroup.inclusion hle g))
      (g := LinearMap.id) (hfixW g)) v
  -- The maps `A^n → W` and `A^n → M` sending the basis to the `w i` and the `m i`.
  let π : IntertwiningMap (trivial A (U' : Subgroup G) (Fin n → A))
      (τ.comp (Subgroup.inclusion hle)) :=
    (Fintype.linearCombination A w).intertwiningMap_of_isIntertwiningMap _ _
      fun g v ↦ (hfixW' g _).symm
  have hπv (v : Fin n → A) : π v = Fintype.linearCombination A w v := rfl
  have hπ : Function.Surjective π :=
    LinearMap.range_eq_top.1 ((Fintype.range_linearCombination A w).trans hw)
  let φ : IntertwiningMap (trivial A (U' : Subgroup G) (Fin n → A))
      (τ.compactInduction.toRepresentation.comp (U' : Subgroup G).subtype) :=
    (e.toLinearMap ∘ₗ π.toLinearMap).intertwiningMap_of_isIntertwiningMap _ _ fun g v ↦ by
      simp only [LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply, trivial_apply]
      conv_lhs => rw [← hfixW' g (π v)]
      -- `g ∈ U'` acts on `c-Ind_U^G τ` through its image in `U`.
      exact IntertwiningMap.isIntertwining _ _ e _ _
  let F := φ.compactInductionLift U'.isOpen
  have hF (v : Fin n → A) : F (compactInductionUnit U'.isOpen v) = e (π v) :=
    φ.compactInductionLift_apply_compactInductionUnit U'.isOpen v
  let μ : IntertwiningMap (trivial A (U' : Subgroup G) (Fin n → A))
      (σ.comp (U' : Subgroup G).subtype) :=
    (Fintype.linearCombination A m).intertwiningMap_of_isIntertwiningMap _ _
      fun g v ↦ by simp [Fintype.linearCombination_apply, hfixM]
  have hμv (v : Fin n → A) : μ v = Fintype.linearCombination A m v := rfl
  let T := μ.compactInductionLift U'.isOpen
  refine ⟨U', n, F, T, fun z ↦ ?_,
    IntertwiningMap.finite_asModule_ker_of_apply_compactInductionUnit U.isOpen U'.isOpen hU hle
      hπ (IsNoetherian.noetherian _) F hF,
    IntertwiningMap.compactInduction_ext U'.isOpen fun v hv ↦ ?_⟩
  · -- The translates of the identity-coset vectors of the `w i` span `c-Ind_U^G τ`.
    have hz : z ∈ Submodule.span A _ :=
      (span_range_compactInduction_compactInductionUnit_eq_top (τ := τ) U.isOpen hw).symm ▸
        Submodule.mem_top (x := z)
    refine (Submodule.span_le (p := LinearMap.range F.toLinearMap)).2 ?_ hz
    rintro _ ⟨⟨g, _, ⟨i, rfl⟩⟩, rfl⟩
    refine ⟨_, (IntertwiningMap.isIntertwining _ _ F g (compactInductionUnit U'.isOpen
      (Pi.single i 1))).trans ?_⟩
    rw [hF, hπv, Fintype.linearCombination_apply_single, one_smul]
  · rw [← compactInductionUnit_apply U'.isOpen v hv, IntertwiningMap.comp_apply,
      IntertwiningMap.comp_apply, hF,
      IntertwiningMap.compactInductionLift_apply_compactInductionUnit]
    rw [hμv, hπv, Fintype.linearCombination_apply, Fintype.linearCombination_apply, map_sum,
      map_sum, map_sum]
    simp [hm]

/-- **Kernels of surjections onto finitely presented representations are of finite type.** Over a
Noetherian ring, a surjection onto a finitely presented representation from a smooth
representation of finite type has a kernel of finite type. This is the smooth counterpart of
`Module.FinitePresentation.fg_ker`, with compact inductions of finite length in place of free
modules of finite rank. -/
theorem IsFinitelyPresented.finite_asModule_ker [IsNoetherianRing A] (h : IsFinitelyPresented ρ)
    [IsSmooth σ] [Module.Finite A[G] σ.asModule] {q : IntertwiningMap σ ρ}
    (hq : Function.Surjective q) : Module.Finite A[G] q.ker.toRepresentation.asModule := by
  obtain ⟨U, W, hU, hW, p, hp, hpker⟩ := h.exists_surjective_finite_asModule_ker
  have : IsNoetherian A W.obj.V := (isFiniteLength_iff_isNoetherian_isArtinian.1 hW).1
  obtain ⟨U', n, F, T, hF, hFker, hqT⟩ := exists_lift hU p hq
  have hpF : Function.Surjective (p.comp F) := hp.comp hF
  have hpFk := IntertwiningMap.finite_asModule_ker_comp
    (V := (trivial A (U' : Subgroup G) (Fin n → A)).compactInduction.toSubmodule)
    (W := W.obj.ρ.compactInduction.toSubmodule) hF hFker hpker
  rw [← hqT] at hpF hpFk
  exact IntertwiningMap.finite_asModule_ker_of_comp
    (V := (trivial A (U' : Subgroup G) (Fin n → A)).compactInduction.toSubmodule) hpF hpFk

end Lift

section Presentation

variable {A : Type u} {G : Type v} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {V V₁ M : Type*} [AddCommGroup V] [Module A V] [AddCommGroup V₁]
  [Module A V₁] [AddCommGroup M] [Module A M] {ρ : Representation A G V}
  {ρ₁ : Representation A G V₁} {σ : Representation A G M}

/-- **Quotients by subrepresentations of finite type.** The quotient of a finitely presented
representation by a subrepresentation of finite type is finitely presented: if `g : ρ → σ` is
surjective with kernel of finite type and `ρ` is finitely presented, then so is `σ`. In
particular the cokernel of an intertwiner between finitely presented representations is finitely
presented. -/
theorem IsFinitelyPresented.of_surjective (h : IsFinitelyPresented ρ) {g : IntertwiningMap ρ σ}
    (hg : Function.Surjective g) (hgk : Module.Finite A[G] g.ker.toRepresentation.asModule) :
    IsFinitelyPresented σ := by
  obtain ⟨U, W, hU, hW, p, hp, hpk⟩ :=
    isFinitelyPresented_iff_exists_surjective_finite_asModule_ker.1 h
  exact isFinitelyPresented_iff_exists_surjective_finite_asModule_ker.2
    ⟨U, W, hU, hW, g.comp p, hg.comp hp, IntertwiningMap.finite_asModule_ker_comp
      (V := W.obj.ρ.compactInduction.toSubmodule) hp hpk hgk⟩

/-- In an exact sequence `ρ₁ → ρ → σ` of representations over a Noetherian ring with `ρ₁` and `σ`
finitely presented, the finitely generated submodules of `ρ` have finite length: such a submodule
is an extension of a finitely generated module killed by the ideal of finite colength killing
`σ` by one killed by the ideal killing `ρ₁`. -/
private theorem isFiniteLength_of_exact [IsNoetherianRing A] {f : IntertwiningMap ρ₁ ρ}
    {g : IntertwiningMap ρ σ} (hfg : Function.Exact f g) (h₁ : IsFinitelyPresented ρ₁)
    (h₃ : IsFinitelyPresented σ) (S : Submodule A V) (hS : S.FG) : IsFiniteLength A S := by
  obtain ⟨I₁, _, hI₁⟩ := h₁.exists_isTorsionBySet
  obtain ⟨I₃, _, hI₃⟩ := h₃.exists_isTorsionBySet
  have : Module.Finite A S := Module.Finite.iff_fg.2 hS
  let N : Submodule A S := (LinearMap.range f.toLinearMap).comap S.subtype
  have hN : IsFiniteLength A N := TauCeti.isFiniteLength_of_isTorsionBySet (I := I₁) fun x a ↦ by
    obtain ⟨u, hu⟩ := x.property
    have hx : ((x : S) : V) = f u := hu.symm
    refine Subtype.ext (Subtype.ext ?_)
    rw [Submodule.coe_smul, Submodule.coe_smul, hx, ← map_smul, hI₁ (x := u) (a := a), map_zero]
    -- The zero of `N` coerces to zero.
    rfl
  have hQ : IsFiniteLength A (S ⧸ N) := TauCeti.isFiniteLength_of_isTorsionBySet (I := I₃)
    fun x a ↦ by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective N x
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine (hfg _).1 ?_
      rw [map_smul, map_smul, Submodule.subtype_apply, hI₃ (x := g x) (a := a)]
  have := (isFiniteLength_iff_isNoetherian_isArtinian.1 hN).2
  have := (isFiniteLength_iff_isNoetherian_isArtinian.1 hQ).2
  have : IsArtinian A S := isArtinian_of_range_eq_ker N.subtype N.mkQ (by
    rw [Submodule.range_subtype, Submodule.ker_mkQ])
  exact isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, this⟩

/-- Let `0 → ρ₁ → ρ → σ` be exact with `ρ₁` finitely presented, and `p : π → ρ` a surjection from a
smooth representation. If the kernel of `π → σ` is of finite type, then so is the kernel of `p`:
`p` maps the former onto the image of `ρ₁`, with the latter as kernel. -/
private theorem finite_asModule_ker_of_finite_asModule_ker_comp [IsNoetherianRing A] {P : Type*}
    [AddCommGroup P] [Module A P] {π : Representation A G P} [IsSmooth π]
    {p : IntertwiningMap π ρ} (hp : Function.Surjective p) {f : IntertwiningMap ρ₁ ρ}
    {g : IntertwiningMap ρ σ} (hf : Function.Injective f) (hfg : Function.Exact f g)
    (h₁ : IsFinitelyPresented ρ₁)
    (hgp : Module.Finite A[G] (g.comp p).ker.toRepresentation.asModule) :
    Module.Finite A[G] p.ker.toRepresentation.asModule := by
  let K := (g.comp p).ker
  have hK (v : K.toSubmodule) : g (p (K.subtype v)) = 0 := by
    rw [Subrepresentation.coe_subtype]
    exact v.property
  let q := (p.comp K.subtype).codRestrict f.range fun v ↦ (hfg _).1 (hK v)
  have hq : Function.Surjective q := fun ⟨_, u, rfl⟩ ↦ by
    obtain ⟨v, hv⟩ := hp (f u)
    have hvK : g (p v) = 0 := by rw [hv]; exact (hfg (f u)).2 ⟨u, rfl⟩
    have hpv : (p.comp K.subtype) ⟨v, hvK⟩ = f u := by
      rw [IntertwiningMap.comp_apply, Subrepresentation.coe_subtype]
      exact hv
    exact ⟨⟨v, hvK⟩, Subtype.ext ((IntertwiningMap.codRestrict_apply_coe _ _ _ _).trans hpv)⟩
  have hqk := (h₁.of_equiv (IntertwiningMap.equivOfRange f hf rfl)).finite_asModule_ker
    (V := f.range.toSubmodule) (σ := K.toRepresentation) hq
  have hkq : (p.comp K.subtype).ker = q.ker := SetLike.ext fun x ↦ by
    rw [IntertwiningMap.mem_ker, IntertwiningMap.mem_ker]
    exact ⟨fun h ↦ Subtype.ext ((IntertwiningMap.codRestrict_apply_coe _ _ _ _).trans h),
      fun h ↦ (IntertwiningMap.codRestrict_apply_coe _ _ _ _).symm.trans (congrArg Subtype.val h)⟩
  refine IntertwiningMap.finite_asModule_ker_of_ker_le (fun x hx ↦ ?_) (hkq ▸ hqk)
  rw [IntertwiningMap.mem_ker] at hx ⊢
  rw [IntertwiningMap.comp_apply, hx, map_zero]

/-- **Extensions of finitely presented representations are finitely presented.** Over a
Noetherian ring, if `0 → ρ₁ → ρ → σ → 0` is exact with `ρ₁` and `σ` finitely presented and `ρ`
smooth, then `ρ` is finitely presented. -/
theorem IsFinitelyPresented.of_exact [IsNoetherianRing A] [IsSmooth ρ] {f : IntertwiningMap ρ₁ ρ}
    {g : IntertwiningMap ρ σ} (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (h₁ : IsFinitelyPresented ρ₁) (h₃ : IsFinitelyPresented σ) :
    IsFinitelyPresented ρ := by
  have := h₁.finite_asModule
  have := h₃.finite_asModule
  have := finite_asModule_of_exact hfg hg
  -- `ρ` is a quotient of a compact induction of finite length, and the kernel of the composite
  -- onto `σ` is of finite type.
  obtain ⟨U, -, hU, -, -, -⟩ := h₁.exists_surjective
  obtain ⟨U, W, hU, hW, p, hp⟩ := exists_smoothRep_compactInduction_surjective_of_isFiniteLength
    (ρ := ρ) ⟨U, hU⟩ (isFiniteLength_of_exact hfg h₁ h₃)
  have := (isFinitelyPresented_compactInduction hU W.obj.ρ hW).finite_asModule
  have hgp : Function.Surjective (g.comp p) := fun z ↦ by
    obtain ⟨y, rfl⟩ := hg z
    obtain ⟨x, rfl⟩ := hp y
    exact ⟨x, IntertwiningMap.comp_apply _ _ _ g p x⟩
  have hgpk := h₃.finite_asModule_ker (M := W.obj.ρ.compactInduction.toSubmodule)
    (σ := W.obj.ρ.compactInduction.toRepresentation) hgp
  exact isFinitelyPresented_iff_exists_surjective_finite_asModule_ker.2
    ⟨U, W, hU, hW, p, hp, finite_asModule_ker_of_finite_asModule_ker_comp
      (P := W.obj.ρ.compactInduction.toSubmodule) hp hf hfg h₁ hgpk⟩

/-- **Finite direct sums of finitely presented representations are finitely presented**, over a
Noetherian ring and for a group with a compact open subgroup, which makes the empty sum finitely
presented. -/
theorem isFinitelyPresented_directSum [IsNoetherianRing A] {ι : Type*} [Finite ι]
    {V : ι → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]
    {ρ : ∀ i, Representation A G (V i)} (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    (h : ∀ i, IsFinitelyPresented (ρ i)) : IsFinitelyPresented (directSum ρ) := by
  classical
  revert V
  refine Finite.induction_empty_option (P := fun ι ↦ ∀ {V : ι → Type w}
    [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)] {ρ : ∀ i, Representation A G (V i)},
    (∀ i, IsFinitelyPresented (ρ i)) → IsFinitelyPresented (directSum ρ)) ?_ ?_ ?_ ι
  · -- Reindexing along an equivalence.
    intro α β e ih V _ _ ρ h
    exact (ih (V := fun a ↦ V (e a)) fun a ↦ h (e a)).of_equiv
      (directSumEquivCongrLeft ρ e.symm).symm
  · -- The empty sum is zero.
    intro V _ _ ρ _
    exact isFinitelyPresented_of_subsingleton hG
  · -- Split off the summand of index `none`: `0 → ρ none → ⨁ ρ → ⨁ ρ ∘ some → 0` is exact.
    intro α _ ih V _ _ ρ h
    have (i : Option α) : IsSmooth (ρ i) := (h i).isSmooth
    let e := DirectSum.lequivProdDirectSum (R := A) (α := V)
    let g : IntertwiningMap (directSum ρ) (directSum fun a ↦ ρ (some a)) :=
      { toLinearMap := (LinearMap.snd A _ _).comp e.toLinearMap
        isIntertwining' := fun t ↦ LinearMap.ext fun x ↦ DFinsupp.ext fun a ↦ by
          simp [e, directSum_apply] }
    refine IsFinitelyPresented.of_exact (IntertwiningMap.lof_injective ρ none) (g := g)
      (fun x ↦ ⟨fun hx ↦ ⟨x none, e.injective (Prod.ext ?_ ?_)⟩, ?_⟩)
      (fun y ↦ ⟨e.symm (0, y), by simp [g]⟩) (h none) (ih fun a ↦ h (some a))
    · simp [e]
    · -- `g` is the second component of `e`, by its definition.
      have hx' : (e x).2 = 0 := hx
      rw [hx']
      ext a
      simp [e, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne]
    · rintro ⟨v, rfl⟩
      ext a
      simp [e, g, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne]

end Presentation

end Representation
