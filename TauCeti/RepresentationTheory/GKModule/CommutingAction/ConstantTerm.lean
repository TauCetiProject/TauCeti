/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.CommutingAction.Constituent

/-!
# Constituents and constant terms

Let `A` be the space of automorphic forms on a reductive group, a `(𝔤, K)`-module with a commuting
action of the finite adelic group. For each of the finitely many standard parabolic subgroups `P`,
the constant term `φ ↦ φ_P` is a joint intertwiner from `A` to a space of functions induced from
the Levi quotient of `P`. If `φ_Q = 0` for every `Q` properly contained in `P`, then `φ_P` is
cuspidal along the Levi quotient. For `P` the whole group, `φ_P = φ`. Langlands deduces that every
automorphic representation is a constituent of a representation induced from a cuspidal one.

This file proves the deduction for an arbitrary `A` and a finite partially ordered family of joint
intertwiners `T i : A → C i`, with a stable submodule `U i` of each `C i` in the role of the
cuspidal part. The inputs are that `T i φ` lies in `U i` as soon as `T j φ = 0` for all `j < i`,
and that `φ = 0` if every `T i φ` vanishes. The conclusion is that each irreducible subquotient of
`A` is a subquotient of some `U i`. If moreover `U i` is a sum of stable submodules, such as those
induced from the individual cuspidal representations, the subquotient occurs in one of these.

If the `T i` have a common kernel, the subquotient occurs in some `U i` or in this kernel, which is
the space of cusp forms when `T i` runs over the proper parabolic subgroups only. This applies to
every finite family of joint intertwiners, with `U i` the whole of `C i`.

The family may be infinite, with a well-founded order on the index set, if the subquotient occurs
in a minimal stable submodule of `A`. Such a submodule exists if `A` is admissible, `K` acts
semisimply, and `G` has arbitrarily small compact open subgroups whose pro-order is invertible in
`k` (`IsAdmissible.exists_minimal_isSubquotientOf`).

In general `A` does not embed in a sum of the `U i`, because `T i φ` need not lie in `U i` when a
smaller `T j φ` is nonzero. This is why the statement is about subquotients.

`Representation.gFiniteSubmodule_coind_directSum` decomposes the compact-finite vectors induced
from a direct sum of representations into those induced from the summands.

## Main statements

In the namespace `TauCeti.GKModule.CommutingAction`:

* `IsSubquotientOf.iInf_ker_or_exists_of_forall_lt_apply_eq_zero`
* `IsSubquotientOf.exists_of_forall_lt_apply_eq_zero`
* `IsIrreducible.iInf_ker_or_exists_of_forall_lt_apply_eq_zero_of_minimal`
* `IsSubquotientOf.iInf_ker_or_exists`
* `IsSubquotientOf.exists_of_forall_lt_apply_eq_zero_iSup`
* `IsIrreducibleAdmissibleSubquotientOf.exists_of_forall_lt_apply_eq_zero_iSup`

## References

* R. P. Langlands, *On the notion of an automorphic representation* (1979), Proposition 2,
  p. 204, and its proof.
-/

public section

namespace TauCeti.GKModule.CommutingAction

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [Representation.IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]
  {M : GKModule Ad V} {N : GKModule Ad W} {G : Type*}
  {ι : Type*} [Finite ι] {D : ι → Type*} [∀ i, AddCommGroup (D i)] [∀ i, Module k (D i)]
  [∀ i, LieRingModule 𝔤 (D i)] [∀ i, LieModule k 𝔤 (D i)] {P : ∀ i, GKModule Ad (D i)}

section Monoid

variable [Monoid G] {A : CommutingAction M G} {B : CommutingAction N G}
  {C : ∀ i, CommutingAction (P i) G}

/-- **Constituents through constant terms and their common kernel.** Let `T i : A → C i` be finitely
many joint intertwiners, indexed by a preorder. Suppose that `T i v` lies in the stable submodule
`U i` whenever `T j v = 0` for all `j < i`. Then every irreducible subquotient of `A` occurs in the
common kernel of the `T i` or in some `U i`. -/
theorem IsSubquotientOf.iInf_ker_or_exists_of_forall_lt_apply_eq_zero [Preorder ι]
    (hB : B.IsIrreducible) (h : B.IsSubquotientOf A) {T : ∀ i, M.Hom (P i)}
    (hT : ∀ i, A.ρ.IsIntertwiningMap (C i).ρ (T i).toLieModuleHom.toLinearMap)
    {U : ∀ i, GKSubmodule (P i)} (hU : ∀ i, (C i).IsStable (U i))
    (hTU : ∀ i v, (∀ j < i, T j v = 0) → T i v ∈ U i) :
    B.IsSubquotientOf (A.submodule (⨅ i, (T i).ker) (isStable_iInf fun i ↦ (hT i).isStable_ker)) ∨
      ∃ i, B.IsSubquotientOf ((C i).submodule (U i) (hU i)) := by
  by_contra! ⟨hker, hno⟩
  have hst (s : Set ι) : A.IsStable (⨅ i ∈ s, (T i).ker) :=
    isStable_iInf fun i ↦ isStable_iInf fun _ ↦ (hT i).isStable_ker
  -- By assumption `B` occurs in no `U i`, so it occurs where any set of the `T i` vanishes.
  have key (s : Set ι) : B.IsSubquotientOf (A.submodule _ (hst sᶜ)) → False := by
    induction s using WellFoundedLT.induction with
    | ind s ih =>
      intro hs
      obtain rfl | hne := s.eq_empty_or_nonempty
      · exact hker (hs.of_le _ (by simp))
      -- For `i` minimal in `s`, all `T j` with `j < i` vanish on the submodule in question.
      obtain ⟨i, hi⟩ := s.toFinite.exists_minimal hne
      refine (hs.inf_ker_or hB (hT i) (hU i) fun v hv ↦ hTU i v fun j hj ↦ ?_).elim
        (fun h ↦ ih (s \ {i}) (Set.sdiff_singleton_ssubset.2 hi.prop) (h.of_le _ ?_)) (hno i)
      · simp only [GKSubmodule.mem_iInf, Hom.mem_ker] at hv
        exact hv j fun hjs ↦ hj.not_ge (hi.le_of_le hjs hj.le)
      · intro v hv
        simp only [GKSubmodule.mem_inf, GKSubmodule.mem_iInf, Hom.mem_ker] at hv ⊢
        intro j hj
        by_cases hji : j = i
        · exact hji ▸ hv.2
        · exact hv.1 j fun hjs ↦ hj ⟨hjs, hji⟩
  exact key Set.univ (h.submodule_top.of_le _ (by simp))

/-- **Constituents through constant terms.** Let `T i : A → C i` be finitely many joint
intertwiners, indexed by a preorder, without common zeros. Suppose that `T i v` lies in the stable
submodule `U i` whenever `T j v = 0` for all `j < i`. Then every irreducible subquotient of `A`
occurs in some `U i`. -/
theorem IsSubquotientOf.exists_of_forall_lt_apply_eq_zero [Preorder ι] (hB : B.IsIrreducible)
    (h : B.IsSubquotientOf A) {T : ∀ i, M.Hom (P i)}
    (hT : ∀ i, A.ρ.IsIntertwiningMap (C i).ρ (T i).toLieModuleHom.toLinearMap)
    {U : ∀ i, GKSubmodule (P i)} (hU : ∀ i, (C i).IsStable (U i))
    (hTU : ∀ i v, (∀ j < i, T j v = 0) → T i v ∈ U i) (hzero : ∀ v, (∀ i, T i v = 0) → v = 0) :
    ∃ i, B.IsSubquotientOf ((C i).submodule (U i) (hU i)) := by
  have := hB.nontrivial
  refine (h.iInf_ker_or_exists_of_forall_lt_apply_eq_zero hB hT hU hTU).resolve_left fun h ↦
    not_isSubquotientOf_bot (h.of_le A.isStable_bot fun v hv ↦ ?_)
  simp only [GKSubmodule.mem_iInf, Hom.mem_ker] at hv
  exact GKSubmodule.mem_bot.2 (hzero v hv)

omit [Finite ι] in
/-- **Constituents through constant terms and their common kernel, for an infinite family.** Let
`T i : A → C i` be joint intertwiners indexed by a well-founded preorder. Suppose that `T i v` lies
in the stable submodule `U i` whenever `T j v = 0` for all `j < i`, and that the irreducible `B`
occurs in a stable submodule `X` of `A` but in no smaller one. Then `B` occurs in the common kernel
of the `T i` or in some `U i`. For conditions under which `X` exists see
`IsAdmissible.exists_minimal_isSubquotientOf`. -/
theorem IsIrreducible.iInf_ker_or_exists_of_forall_lt_apply_eq_zero_of_minimal [Preorder ι]
    [WellFoundedLT ι] (hB : B.IsIrreducible) {X : GKSubmodule M}
    (hX : Minimal (fun X ↦ ∃ hX : A.IsStable X, B.IsSubquotientOf (A.submodule X hX)) X)
    {T : ∀ i, M.Hom (P i)}
    (hT : ∀ i, A.ρ.IsIntertwiningMap (C i).ρ (T i).toLieModuleHom.toLinearMap)
    {U : ∀ i, GKSubmodule (P i)} (hU : ∀ i, (C i).IsStable (U i))
    (hTU : ∀ i v, (∀ j < i, T j v = 0) → T i v ∈ U i) :
    B.IsSubquotientOf (A.submodule (⨅ i, (T i).ker) (isStable_iInf fun i ↦ (hT i).isStable_ker)) ∨
      ∃ i, B.IsSubquotientOf ((C i).submodule (U i) (hU i)) := by
  refine or_iff_not_imp_right.2 fun hno ↦ ?_
  obtain ⟨_, hBX⟩ := hX.prop
  -- If all `T j` with `j < i` vanish on `X`, then `B` occurs in the kernel of `T i` on `X`.
  have key (i : ι) : X ≤ (T i).ker := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have h := (hBX.inf_ker_or hB (hT i) (hU i) fun v hv ↦ hTU i v fun j hj ↦
        Hom.mem_ker.1 (ih j hj hv)).resolve_right fun h ↦ hno ⟨i, h⟩
      exact (hX.le_of_le ⟨_, h⟩ inf_le_left).trans inf_le_right
  exact hBX.of_le _ (le_iInf key)

/-- **The common kernel of finitely many joint intertwiners** `T i : A → C i`: an irreducible
subquotient of `A` occurs in the common kernel or in some `C i`. For automorphic forms and their
constant terms along the finitely many standard proper parabolic subgroups, the common kernel is the
space of cusp forms. -/
theorem IsSubquotientOf.iInf_ker_or_exists (hB : B.IsIrreducible) (h : B.IsSubquotientOf A)
    {T : ∀ i, M.Hom (P i)}
    (hT : ∀ i, A.ρ.IsIntertwiningMap (C i).ρ (T i).toLieModuleHom.toLinearMap) :
    B.IsSubquotientOf (A.submodule (⨅ i, (T i).ker) (isStable_iInf fun i ↦ (hT i).isStable_ker)) ∨
      ∃ i, B.IsSubquotientOf (C i) :=
  -- Every order on the index set will do, since `U i` is the whole of `C i`.
  let _ : Preorder ι := Preorder.lift fun _ ↦ ()
  (h.iInf_ker_or_exists_of_forall_lt_apply_eq_zero hB hT (fun i ↦ (C i).isStable_top)
    fun _ _ _ ↦ GKSubmodule.mem_top _).imp_right
      fun ⟨i, hi⟩ ↦ ⟨i, hi.trans (isSubquotientOf_submodule _ _ _)⟩

/-- In the situation of `IsSubquotientOf.exists_of_forall_lt_apply_eq_zero`, let `T i v` lie in a
sum of stable submodules `U i s` of `C i` whenever `T j v = 0` for all `j < i`. Then every
irreducible subquotient of `A` occurs in some `U i s`. For automorphic forms the `U i s` are the
representations induced from the cuspidal representations `s` of the Levi quotient. -/
theorem IsSubquotientOf.exists_of_forall_lt_apply_eq_zero_iSup [Preorder ι] (hB : B.IsIrreducible)
    (h : B.IsSubquotientOf A) {T : ∀ i, M.Hom (P i)}
    (hT : ∀ i, A.ρ.IsIntertwiningMap (C i).ρ (T i).toLieModuleHom.toLinearMap)
    {κ : ι → Type*} {U : ∀ i, κ i → GKSubmodule (P i)} (hU : ∀ i s, (C i).IsStable (U i s))
    (hTU : ∀ i v, (∀ j < i, T j v = 0) → T i v ∈ ⨆ s, U i s)
    (hzero : ∀ v, (∀ i, T i v = 0) → v = 0) :
    ∃ i s, B.IsSubquotientOf ((C i).submodule (U i s) (hU i s)) := by
  obtain ⟨i, hi⟩ :=
    h.exists_of_forall_lt_apply_eq_zero hB hT (fun i ↦ isStable_iSup (hU i)) hTU hzero
  exact ⟨i, hi.exists_of_iSup hB (hU i)⟩

end Monoid

section Group

variable [Group G] [TopologicalSpace G] {A : CommutingAction M G} {B : CommutingAction N G}
  {C : ∀ i, CommutingAction (P i) G}

/-- **Admissible constituents through constant terms.** In the situation of
`IsSubquotientOf.exists_of_forall_lt_apply_eq_zero_iSup`, an irreducible admissible subquotient of
`A` is an irreducible admissible subquotient of some `U i s`. When `A` is the space of automorphic
forms, the `T i` are the constant terms and the `U i s` are induced from cuspidal representations,
this is the step from automorphic representations to constituents of cuspidal induction. -/
theorem IsIrreducibleAdmissibleSubquotientOf.exists_of_forall_lt_apply_eq_zero_iSup [Preorder ι]
    (h : B.IsIrreducibleAdmissibleSubquotientOf A) {T : ∀ i, M.Hom (P i)}
    (hT : ∀ i, A.ρ.IsIntertwiningMap (C i).ρ (T i).toLieModuleHom.toLinearMap)
    {κ : ι → Type*} {U : ∀ i, κ i → GKSubmodule (P i)} (hU : ∀ i s, (C i).IsStable (U i s))
    (hTU : ∀ i v, (∀ j < i, T j v = 0) → T i v ∈ ⨆ s, U i s)
    (hzero : ∀ v, (∀ i, T i v = 0) → v = 0) :
    ∃ i s, B.IsIrreducibleAdmissibleSubquotientOf ((C i).submodule (U i s) (hU i s)) :=
  let ⟨i, s, hs⟩ :=
    h.isSubquotientOf.exists_of_forall_lt_apply_eq_zero_iSup h.isIrreducible hT hU hTU hzero
  ⟨i, s, h.isIrreducible, h.isAdmissible, hs⟩

end Group

end TauCeti.GKModule.CommutingAction
