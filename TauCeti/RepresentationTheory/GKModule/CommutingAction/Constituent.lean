/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.CommutingAction
import TauCeti.RingTheory.Noetherian.LinearMap

/-!
# Irreducible constituents and filtrations

Let `A` be a `(𝔤, K)`-module with a commuting action of `G`, and let `B` be irreducible for the
three actions. This file locates `B` in `A`: if `B` is a subquotient of `A`, then it is already a
subquotient of a smaller piece. No finite length is assumed, so there need not be a composition
series, and the arguments follow a single vector instead.

* For a joint intertwiner `q : A → C`, the representation `B` occurs in the kernel of `q` or in
  every stable submodule of `C` that contains the image.
* If `A` is a sum of stable submodules, over any index set, then `B` occurs in one of them.
* If `S` is a locally nilpotent joint endomorphism of `A`, then `B` occurs in the kernel of `S`.
  The same holds for the common kernel of a commuting family of such endomorphisms, provided each
  vector lies in a finite-dimensional subspace stable under the family.

The last statement applies to generalized eigenspaces. Let `T i` be commuting joint endomorphisms
of `A` such that each vector lies in a finite-dimensional subspace stable under all of them and is
a generalized eigenvector of every `T i` for a scalar `c i`. The joint eigenvectors for the `c i`
may form a much smaller submodule, but each irreducible constituent of `A` occurs in it.

## Main statements

* `TauCeti.GKModule.CommutingAction.IsSubquotientOf.inf_ker_or`
* `TauCeti.GKModule.CommutingAction.IsSubquotientOf.submodule_or_quotient`
* `TauCeti.GKModule.CommutingAction.IsSubquotientOf.exists_of_iSup`
* `TauCeti.GKModule.CommutingAction.IsSubquotientOf.iInf_ker_of_locallyNilpotent`
* `TauCeti.GKModule.CommutingAction.IsSubquotientOf.iInf_eigenspace`

## References

* R. P. Langlands, *On the notion of an automorphic representation* (1979), pp. 203–207, whose
  proof of Proposition 2 uses the first two statements for spaces of automorphic forms.
-/

public section

namespace TauCeti.GKModule.CommutingAction

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [Representation.IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]
  {D : Type*} [AddCommGroup D] [Module k D] [LieRingModule 𝔤 D] [LieModule k 𝔤 D]
  {M : GKModule Ad V} {N : GKModule Ad W} {P : GKModule Ad D} {G : Type*} [Monoid G]
  {A : CommutingAction M G} {B : CommutingAction N G} {C : CommutingAction P G}

/-! ### Subquotients of a stable submodule -/

/-- A subquotient of the stable submodule `X` is a quotient of a stable submodule of the ambient
module that lies in `X`. -/
theorem isSubquotientOf_submodule_iff {X : GKSubmodule M} (hX : A.IsStable X) :
    B.IsSubquotientOf (A.submodule X hX) ↔
      ∃ (U : GKSubmodule M) (hU : A.IsStable U) (f : (M.submodule U).Hom N), U ≤ X ∧
        (A.submodule U hU).ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap ∧
          Function.Surjective f := by
  constructor
  · intro h
    obtain ⟨T, hT, f, hf, hs⟩ := (isSubquotientOf_iff _ _).1 h
    let i := X.incl.comp T.incl
    have hi : ((A.submodule X hX).submodule T hT).ρ.IsIntertwiningMap A.ρ
        i.toLieModuleHom.toLinearMap :=
      (A.isIntertwiningMap_incl X hX).comp_gkModuleHom
        ((A.submodule X hX).isIntertwiningMap_incl T hT)
    have hr : Function.Bijective i.rangeRestrict := by
      refine Hom.rangeRestrict_bijective ?_
      rw [Hom.coe_comp]
      exact X.incl_injective.comp T.incl_injective
    refine ⟨i.range, hi.isStable_range, f.comp (i.rangeRestrict.inverse hr), ?_,
      hf.comp_gkModuleHom (isIntertwiningMap_inverse _ hi.rangeRestrict_gkModuleHom hr), ?_⟩
    · intro x hx
      obtain ⟨v, rfl⟩ := Hom.mem_range.1 hx
      rw [Hom.comp_apply, GKSubmodule.coe_incl]
      exact (T.incl v).property
    · rw [Hom.coe_comp]
      exact hs.comp (i.rangeRestrict.inverse_bijective hr).2
  · rintro ⟨U, hU, f, hle, hf, hs⟩
    exact ((IsSubquotientOf.refl _).of_surjective f hf hs).of_le hX hle

/-- A subquotient of a stable submodule `Y` of a stable submodule `X` of `A` is a subquotient of
every stable submodule of `A` that contains the vectors of `Y`. -/
theorem IsSubquotientOf.of_submodule_submodule {X : GKSubmodule M} {hX : A.IsStable X}
    {Y : GKSubmodule (M.submodule X)} {hY : (A.submodule X hX).IsStable Y}
    (h : B.IsSubquotientOf ((A.submodule X hX).submodule Y hY)) {Z : GKSubmodule M}
    (hZ : A.IsStable Z) (hYZ : ∀ v ∈ Y, (v : V) ∈ Z) : B.IsSubquotientOf (A.submodule Z hZ) := by
  have hq (v) : X.incl.comp Y.incl v = (v.val : V) := by
    rw [Hom.comp_apply, GKSubmodule.coe_incl, GKSubmodule.coe_incl]
  have hm (v) : X.incl.comp Y.incl v ∈ Z := (hq v).symm ▸ hYZ v v.property
  refine h.of_injective ((X.incl.comp Y.incl).codRestrict Z hm)
    (((A.isIntertwiningMap_incl X hX).comp_gkModuleHom
      ((A.submodule X hX).isIntertwiningMap_incl Y hY)).codRestrict_gkModuleHom hZ hm)
        fun v w hvw ↦ ?_
  have := congrArg Subtype.val hvw
  rw [Hom.codRestrict_apply_coe, Hom.codRestrict_apply_coe, hq, hq] at this
  exact Subtype.ext (Subtype.ext this)

/-- A subquotient of `A` is a subquotient of the submodule `⊤` of `A`. -/
theorem IsSubquotientOf.submodule_top (h : B.IsSubquotientOf A) :
    B.IsSubquotientOf (A.submodule ⊤ A.isStable_top) := by
  obtain ⟨T, hT, f, hf, hs⟩ := (isSubquotientOf_iff _ _).1 h
  exact (isSubquotientOf_submodule_iff _).2 ⟨T, hT, f, le_top, hf, hs⟩

/-- The zero submodule has no nonzero subquotients. -/
theorem not_isSubquotientOf_bot [Nontrivial W] :
    ¬ B.IsSubquotientOf (A.submodule ⊥ A.isStable_bot) := by
  intro h
  obtain ⟨T, _, f, _, hs⟩ := (isSubquotientOf_iff _ _).1 h
  obtain ⟨v, hv⟩ := hs.exists.1 (exists_ne (0 : W))
  have hv0 : v = 0 := Subtype.ext (Subtype.ext (GKSubmodule.mem_bot.1 v.val.property))
  exact hv (by rw [hv0, map_zero])

/-- An irreducible quotient of a stable submodule `U` occurs in every stable submodule that
contains a vector of `U` with nonzero image. -/
theorem IsIrreducible.isSubquotientOf_submodule_of_apply_ne_zero (hB : B.IsIrreducible)
    {U : GKSubmodule M} (hU : A.IsStable U) {f : (M.submodule U).Hom N}
    (hf : (A.submodule U hU).ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap)
    {v : U.toLieSubmodule} (hv : f v ≠ 0) {X : GKSubmodule M} (hX : A.IsStable X)
    (hvX : (v : V) ∈ X) : B.IsSubquotientOf (A.submodule X hX) := by
  have hUX := hU.inf hX
  have hm (w : (U ⊓ X).toLieSubmodule) : (U ⊓ X).incl w ∈ U := by
    rw [GKSubmodule.coe_incl]
    exact (GKSubmodule.mem_inf.1 w.property).1
  have hi := hf.comp_gkModuleHom ((A.isIntertwiningMap_incl _ hUX).codRestrict_gkModuleHom hU hm)
  refine (isSubquotientOf_submodule_iff hX).2 ⟨U ⊓ X, hUX, _, inf_le_right, hi,
    hB.surjective_of_exists_ne_zero hi ⟨⟨v, GKSubmodule.mem_inf.2 ⟨v.property, hvX⟩⟩, ?_⟩⟩
  rw [Hom.comp_apply]
  convert hv
  exact Subtype.ext (by rw [Hom.codRestrict_apply_coe, GKSubmodule.coe_incl])

/-! ### Exact sequences and sums -/

/-- Let `q : A → C` be a joint intertwiner that maps the stable submodule `X` into the stable
submodule `Y`. An irreducible subquotient of `X` occurs in the kernel of `q` on `X`, or in `Y`. -/
theorem IsSubquotientOf.inf_ker_or (hB : B.IsIrreducible) {X : GKSubmodule M}
    {hX : A.IsStable X} (h : B.IsSubquotientOf (A.submodule X hX)) {q : M.Hom P}
    (hq : A.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap) {Y : GKSubmodule P}
    (hY : C.IsStable Y) (hXY : ∀ x ∈ X, q x ∈ Y) :
    B.IsSubquotientOf (A.submodule (X ⊓ q.ker) (hX.inf hq.isStable_ker)) ∨
      B.IsSubquotientOf (C.submodule Y hY) := by
  obtain ⟨U, hU, f, hle, hf, hs⟩ := (isSubquotientOf_submodule_iff hX).1 h
  let p := q.comp U.incl
  have hp : (A.submodule U hU).ρ.IsIntertwiningMap C.ρ p.toLieModuleHom.toLinearMap :=
    hq.comp_gkModuleHom (A.isIntertwiningMap_incl U hU)
  have hpv (v : U.toLieSubmodule) : p v = q v := by
    rw [Hom.comp_apply, GKSubmodule.coe_incl]
  by_cases hker : p.ker ≤ f.ker
  · -- `f` factors through the image of `U`, which lies in `Y`.
    right
    have hrker : p.rangeRestrict.ker ≤ f.ker := p.ker_rangeRestrict.trans_le hker
    refine (isSubquotientOf_submodule_iff hY).2 ⟨p.range, hp.isStable_range,
      p.rangeRestrict.liftOfSurjective p.rangeRestrict_surjective f hrker, ?_,
      hp.rangeRestrict_gkModuleHom.liftOfSurjective_gkModuleHom hf p.rangeRestrict_surjective
        hrker, fun w ↦ ?_⟩
    · intro y hy
      obtain ⟨v, rfl⟩ := Hom.mem_range.1 hy
      rw [hpv]
      exact hXY _ (hle v.property)
    · obtain ⟨v, rfl⟩ := hs w
      exact ⟨p.rangeRestrict v, Hom.liftOfSurjective_apply _ _ _ _ _⟩
  · -- Some vector of `U` in the kernel of `q` has nonzero image in `B`.
    left
    obtain ⟨v, hv, hfv⟩ := not_le_iff_exists_mem_notMem.1 hker
    refine hB.isSubquotientOf_submodule_of_apply_ne_zero hU hf (fun h ↦ hfv (Hom.mem_ker.2 h)) _
      (GKSubmodule.mem_inf.2 ⟨hle v.property, Hom.mem_ker.2 ?_⟩)
    rw [← hpv]
    exact Hom.mem_ker.1 hv

/-- An irreducible subquotient of `A` occurs in a given stable submodule or in the quotient by
it. -/
theorem IsSubquotientOf.submodule_or_quotient (hB : B.IsIrreducible) (h : B.IsSubquotientOf A)
    {U : GKSubmodule M} (hU : A.IsStable U) :
    B.IsSubquotientOf (A.submodule U hU) ∨ B.IsSubquotientOf (A.quotient U hU) := by
  refine (h.submodule_top.inf_ker_or hB (A.isIntertwiningMap_mkQ U hU) (isStable_top _)
    fun _ _ ↦ GKSubmodule.mem_top _).imp (fun h ↦ h.of_le hU ?_)
    fun h ↦ h.trans (isSubquotientOf_submodule _ _ _)
  rw [GKSubmodule.ker_mkQ]
  exact inf_le_right

/-- An irreducible subquotient of a sum of two stable submodules occurs in one of them. -/
theorem IsSubquotientOf.or_of_sup (hB : B.IsIrreducible) {X Y : GKSubmodule M}
    (hX : A.IsStable X) (hY : A.IsStable Y)
    (h : B.IsSubquotientOf (A.submodule (X ⊔ Y) (hX.sup hY))) :
    B.IsSubquotientOf (A.submodule X hX) ∨ B.IsSubquotientOf (A.submodule Y hY) := by
  let p := X.mkQ.comp Y.incl
  have hp : (A.submodule Y hY).ρ.IsIntertwiningMap (A.quotient X hX).ρ
      p.toLieModuleHom.toLinearMap :=
    (A.isIntertwiningMap_mkQ X hX).comp_gkModuleHom (A.isIntertwiningMap_incl Y hY)
  refine (h.inf_ker_or hB (A.isIntertwiningMap_mkQ X hX) hp.isStable_range ?_).imp
    (fun h ↦ h.of_le hX ?_) fun h ↦ h.trans ?_
  · intro v hv
    obtain ⟨x, hx, y, hy, rfl⟩ := GKSubmodule.mem_sup.1 hv
    refine Hom.mem_range.2 ⟨⟨y, hy⟩, ?_⟩
    have hx0 : X.mkQ x = 0 := by rwa [← Hom.mem_ker, GKSubmodule.ker_mkQ]
    rw [map_add, hx0, zero_add, Hom.comp_apply, GKSubmodule.coe_incl]
  · rw [GKSubmodule.ker_mkQ]
    exact inf_le_right
  · exact (IsSubquotientOf.refl _).of_surjective p.rangeRestrict hp.rangeRestrict_gkModuleHom
      p.rangeRestrict_surjective

/-- An irreducible subquotient of a sum of stable submodules, over any index set, occurs in one
of them. -/
theorem IsSubquotientOf.exists_of_iSup (hB : B.IsIrreducible) {ι : Type*} {U : ι → GKSubmodule M}
    (hU : ∀ i, A.IsStable (U i))
    (h : B.IsSubquotientOf (A.submodule (⨆ i, U i) (isStable_iSup hU))) :
    ∃ i, B.IsSubquotientOf (A.submodule (U i) (hU i)) := by
  classical
  have hs (s : Finset ι) : A.IsStable (⨆ i ∈ s, U i) :=
    isStable_iSup fun i ↦ isStable_iSup fun _ ↦ hU i
  -- One vector with nonzero image lies in a finite partial sum.
  obtain ⟨T, hT, f, hle, hf, hsurj⟩ := (isSubquotientOf_submodule_iff _).1 h
  have := hB.nontrivial
  obtain ⟨v, hw⟩ := hsurj.exists.1 (exists_ne (0 : W))
  obtain ⟨s, hvs⟩ := GKSubmodule.mem_iSup_iff_exists_finset.1 (hle v.property)
  have key (s : Finset ι) (h : B.IsSubquotientOf (A.submodule _ (hs s))) :
      ∃ i, B.IsSubquotientOf (A.submodule (U i) (hU i)) := by
    induction s using Finset.induction_on with
    | empty =>
      exact (not_isSubquotientOf_bot (h.of_le A.isStable_bot (by simp))).elim
    | insert i s _ ih =>
      exact ((h.of_le ((hU i).sup (hs s)) (Finset.iSup_insert _ _ _).le).or_of_sup hB).elim
        (fun h ↦ ⟨i, h⟩) ih
  exact key s (hB.isSubquotientOf_submodule_of_apply_ne_zero hT hf hw (hs s) hvs)

/-! ### Locally nilpotent endomorphisms -/

/-- Let `S` be a joint endomorphism that preserves the stable submodule `X` and is locally
nilpotent on it. An irreducible subquotient of `X` occurs in the kernel of `S` on `X`. -/
theorem IsSubquotientOf.inf_ker_of_locallyNilpotent (hB : B.IsIrreducible) {X : GKSubmodule M}
    {hX : A.IsStable X} (h : B.IsSubquotientOf (A.submodule X hX)) {S : M.Hom M}
    (hS : A.ρ.IsIntertwiningMap A.ρ S.toLieModuleHom.toLinearMap) (hSX : ∀ x ∈ X, S x ∈ X)
    (hnil : ∀ x ∈ X, ∃ n : ℕ, S^[n] x = 0) :
    B.IsSubquotientOf (A.submodule (X ⊓ S.ker) (hX.inf hS.isStable_ker)) := by
  have := hB.nontrivial
  -- `F n` consists of the vectors of `X` killed by `S ^ n`, and `S` maps `F (n + 1)` to `F n`.
  let F : ℕ → GKSubmodule M := Nat.rec ⊥ fun _ Y ↦ X ⊓ Y.comap S
  have hF (n : ℕ) : A.IsStable (F n) := by
    induction n with
    | zero => exact A.isStable_bot
    | succ n ih => exact hX.inf (hS.isStable_comap ih)
  have hmem (n : ℕ) : ∀ x ∈ X, S^[n] x = 0 → x ∈ F n := by
    induction n with
    | zero => exact fun x _ hx ↦ GKSubmodule.mem_bot.2 hx
    | succ n ih =>
      intro x hx h
      rw [Function.iterate_succ_apply] at h
      exact GKSubmodule.mem_inf.2 ⟨hx, GKSubmodule.mem_comap.2 (ih _ (hSX x hx) h)⟩
  have key (n : ℕ) (h : B.IsSubquotientOf (A.submodule (F n) (hF n))) :
      B.IsSubquotientOf (A.submodule (X ⊓ S.ker) (hX.inf hS.isStable_ker)) := by
    induction n with
    | zero => exact (not_isSubquotientOf_bot h).elim
    | succ n ih =>
      refine (h.inf_ker_or hB hS (hF n) fun x hx ↦ ?_).elim
        (fun h ↦ h.of_le _ (inf_le_inf_right _ inf_le_left)) ih
      exact GKSubmodule.mem_comap.1 (GKSubmodule.mem_inf.1 hx).2
  obtain ⟨n, hn⟩ := (h.of_le (isStable_iSup hF) fun x hx ↦
    let ⟨n, hn⟩ := hnil x hx
    le_iSup F n (hmem n x hx hn)).exists_of_iSup hB hF
  exact key n hn

/-- The version of `IsSubquotientOf.inf_ker_of_locallyNilpotent` for finitely many endomorphisms
that commute on `X`. -/
theorem IsSubquotientOf.inf_biInf_ker_of_locallyNilpotent (hB : B.IsIrreducible)
    {X : GKSubmodule M} {hX : A.IsStable X} (h : B.IsSubquotientOf (A.submodule X hX))
    {ι : Type*} {S : ι → M.Hom M}
    (hS : ∀ i, A.ρ.IsIntertwiningMap A.ρ (S i).toLieModuleHom.toLinearMap)
    (hcomm : ∀ i j, ∀ x ∈ X, S i (S j x) = S j (S i x)) (hSX : ∀ i, ∀ x ∈ X, S i x ∈ X)
    (hnil : ∀ i, ∀ x ∈ X, ∃ n : ℕ, (S i)^[n] x = 0) (s : Finset ι) :
    B.IsSubquotientOf (A.submodule (X ⊓ ⨅ i ∈ s, (S i).ker)
      (hX.inf (isStable_iInf fun i ↦ isStable_iInf fun _ ↦ (hS i).isStable_ker))) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact h.of_le _ (by simp)
  | insert a s _ ih =>
    refine (ih.inf_ker_of_locallyNilpotent hB (hS a) (fun x hx ↦ ?_)
      fun x hx ↦ hnil a x (GKSubmodule.mem_inf.1 hx).1).of_le _ ?_
    · obtain ⟨hxX, hx⟩ := GKSubmodule.mem_inf.1 hx
      refine GKSubmodule.mem_inf.2 ⟨hSX a x hxX, ?_⟩
      simp only [GKSubmodule.mem_iInf, Hom.mem_ker] at hx ⊢
      exact fun i hi ↦ by rw [hcomm i a x hxX, hx i hi, map_zero]
    · rw [Finset.iInf_insert, inf_assoc, inf_comm (S a).ker]

/-- Let `E` be a finite-dimensional subspace stable under joint endomorphisms `S i`, and let `X`
be contained in every stable submodule that contains `E`. Then finitely many of the `S i` cut out
the common kernel of all of them on `X`, since finitely many span the restrictions to `E`. -/
private theorem exists_finset_inf_biInf_ker_le {ι : Type*} {S : ι → M.Hom M}
    (hS : ∀ i, A.ρ.IsIntertwiningMap A.ρ (S i).toLieModuleHom.toLinearMap)
    {E : Submodule k V} [FiniteDimensional k E] (hSE : ∀ i, ∀ w ∈ E, S i w ∈ E)
    {X : GKSubmodule M} (hXle : ∀ Y : GKSubmodule M, A.IsStable Y → (∀ w ∈ E, w ∈ Y) → X ≤ Y) :
    ∃ s : Finset ι, X ⊓ ⨅ i ∈ s, (S i).ker ≤ ⨅ j, (S j).ker := by
  classical
  let L (i : ι) : Module.End k E := (S i).toLieModuleHom.toLinearMap.restrict (hSE i)
  obtain ⟨s, hspan⟩ := exists_finset_span_image_eq k L
  refine ⟨s, le_iInf fun j x hx ↦ ?_⟩
  obtain ⟨hxX, hx⟩ := GKSubmodule.mem_inf.1 hx
  simp only [GKSubmodule.mem_iInf, Hom.mem_ker] at hx
  have hj : L j ∈ Submodule.span k (L '' s) := by
    rw [hspan]
    exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun k).1 hj
  -- The relation `S j = ∑ c i • S i` holds on `E`, hence on the stable submodule `R.ker ⊇ X`.
  let R : M.Hom M := S j - ∑ i : s, c i • S i
  have hR (y : V) : R y = S j y - ∑ i : s, c i • S i y := by simp [R]
  have hRX : X ≤ R.ker := by
    have hRi : A.ρ.IsIntertwiningMap A.ρ R.toLieModuleHom.toLinearMap :=
      (hS j).sub_gkModuleHom (.sum_gkModuleHom fun i _ ↦ (hS i).smul_gkModuleHom (c i))
    refine hXle _ hRi.isStable_ker fun y hy ↦ ?_
    rw [Hom.mem_ker, hR, sub_eq_zero]
    have hL (i : ι) : (L i ⟨y, hy⟩ : V) = S i y := by
      rw [LinearMap.coe_restrict_apply, LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom]
    have hy' : ∑ i : s, c i • L i ⟨y, hy⟩ = L j ⟨y, hy⟩ := by
      rw [← hc, LinearMap.sum_apply]
      simp only [LinearMap.smul_apply]
    rw [← hL j, ← hy', Submodule.coe_sum]
    simp only [Submodule.coe_smul, hL]
  have hRx := Hom.mem_ker.1 (hRX hxX)
  rw [hR, Finset.sum_eq_zero fun i _ ↦ by rw [hx i i.property, smul_zero], sub_zero] at hRx
  exact Hom.mem_ker.2 hRx

/-- Let `S i` be commuting joint endomorphisms of `A` that are locally nilpotent, and let every
vector lie in a finite-dimensional subspace stable under all of them. An irreducible subquotient
of `A` occurs in the common kernel of the `S i`. The index set may be infinite. -/
theorem IsSubquotientOf.iInf_ker_of_locallyNilpotent (hB : B.IsIrreducible)
    (h : B.IsSubquotientOf A) {ι : Type*} {S : ι → M.Hom M}
    (hS : ∀ i, A.ρ.IsIntertwiningMap A.ρ (S i).toLieModuleHom.toLinearMap)
    (hcomm : ∀ i j v, S i (S j v) = S j (S i v))
    (hfin : ∀ v, ∃ E : Submodule k V, FiniteDimensional k E ∧ v ∈ E ∧ ∀ i, ∀ w ∈ E, S i w ∈ E)
    (hnil : ∀ i v, ∃ n : ℕ, (S i)^[n] v = 0) :
    B.IsSubquotientOf
      (A.submodule (⨅ i, (S i).ker) (isStable_iInf fun i ↦ (hS i).isStable_ker)) := by
  obtain ⟨T, hT, f, hf, v, hw⟩ := (isSubquotientOf_iff_exists_ne_zero hB).1 h
  obtain ⟨E, hE, hvE, hSE⟩ := hfin v
  -- `B` occurs in the stable submodule `X` generated by `E`.
  let X : GKSubmodule M := sInf {Y | A.IsStable Y ∧ ∀ w ∈ E, w ∈ Y}
  have hX : A.IsStable X := isStable_sInf fun Y hY ↦ hY.1
  have hXle (Y : GKSubmodule M) (hY : A.IsStable Y) (hEY : ∀ w ∈ E, w ∈ Y) : X ≤ Y :=
    sInf_le ⟨hY, hEY⟩
  have hEX : ∀ w ∈ E, w ∈ X := fun w hw ↦ GKSubmodule.mem_sInf.2 fun Y hY ↦ hY.2 w hw
  have hSX (i : ι) : ∀ x ∈ X, S i x ∈ X := fun x hx ↦ GKSubmodule.mem_comap.1 <|
    hXle _ ((hS i).isStable_comap hX) (fun w hw ↦ GKSubmodule.mem_comap.2 (hEX _ (hSE i w hw))) hx
  have hBX : B.IsSubquotientOf (A.submodule X hX) :=
    hB.isSubquotientOf_submodule_of_apply_ne_zero hT hf hw hX (hEX v hvE)
  obtain ⟨s, hle⟩ := exists_finset_inf_biInf_ker_le hS hSE hXle
  exact (hBX.inf_biInf_ker_of_locallyNilpotent hB hS (fun i j x _ ↦ hcomm i j x) hSX
    (fun i x _ ↦ hnil i x) s).of_le _ hle

/-- Let `T i` be commuting joint endomorphisms of `A` such that every vector lies in a
finite-dimensional subspace stable under all of them, and is a generalized eigenvector of each
`T i` for the scalar `c i`. An irreducible subquotient of `A` occurs in the submodule of ordinary
joint eigenvectors. -/
theorem IsSubquotientOf.iInf_eigenspace (hB : B.IsIrreducible)
    (h : B.IsSubquotientOf A) {ι : Type*} {T : ι → M.Hom M} {c : ι → k}
    (hT : ∀ i, A.ρ.IsIntertwiningMap A.ρ (T i).toLieModuleHom.toLinearMap)
    (hcomm : ∀ i j v, T i (T j v) = T j (T i v))
    (hfin : ∀ v, ∃ E : Submodule k V, FiniteDimensional k E ∧ v ∈ E ∧ ∀ i, ∀ w ∈ E, T i w ∈ E)
    (hgen : ∀ i v, ∃ n : ℕ, (T i - c i • Hom.id M)^[n] v = 0) :
    B.IsSubquotientOf (A.submodule (⨅ i, (T i).eigenspace (c i))
      (isStable_iInf fun i ↦ (hT i).isStable_eigenspace (c i))) := by
  have hS (i : ι) : A.ρ.IsIntertwiningMap A.ρ
      (T i - c i • Hom.id M).toLieModuleHom.toLinearMap :=
    (hT i).sub_smul_id_gkModuleHom (c i)
  have hSv (i : ι) (v : V) : (T i - c i • Hom.id M) v = T i v - c i • v := by
    rw [sub_apply, smul_apply, Hom.id_apply]
  refine (h.iInf_ker_of_locallyNilpotent hB hS (fun i j v ↦ ?_) (fun v ↦ ?_) hgen).of_le _
    (iInf_mono fun i ↦ (Hom.ker_sub_smul_id (T i) (c i)).le)
  · simp only [hSv, map_sub, map_smul, hcomm i j, smul_sub, smul_comm (c i) (c j)]
    abel
  · obtain ⟨E, hE, hv, hTE⟩ := hfin v
    refine ⟨E, hE, hv, fun i w hw ↦ ?_⟩
    rw [hSv]
    exact E.sub_mem (hTE i w hw) (E.smul_mem (c i) hw)

end TauCeti.GKModule.CommutingAction
