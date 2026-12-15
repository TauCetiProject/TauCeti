/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.Topology.AlexandrovDiscrete
public import TauCeti.Topology.Algebra.PontryaginDual.Exact
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Analysis.Complex.Circle.Torsion
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Pontryagin biduality for profinite abelian groups and discrete torsion groups

For a profinite abelian group, every finite family of characters factors through a common finite
quotient. Finite biduality realizes a bidual character as evaluation on each such family.
Compactness gives a point that works for all characters at once, and characters separate points.

The dual of a discrete torsion group is profinite, since evaluation at each element takes
values in a finite group of roots of unity. Biduality on that compact dual then gives
biduality on the discrete torsion group, using separation by characters on discrete
abelian groups.

The dual of a torsion-free profinite abelian group is divisible. For every positive power,
the power map on the original group is a closed embedding, and dual restriction along it
is the corresponding power map on characters. A discrete abelian group is divisible
exactly when its dual is torsion-free.

## Main definitions and results

* `PontryaginDual.evalEquivOfProfinite` and `IsMulTorsion.pontryaginDualEvalEquivOfDiscrete` —
  evaluation as an isomorphism of topological groups.
* `PontryaginDual.isMulTorsion_of_compactSpace_of_nonarchimedean` — the dual of a compact
  nonarchimedean group is torsion.
* `IsMulTorsion.totallyDisconnectedSpace_pontryaginDual` — a torsion monoid has a totally
  disconnected dual.
* `PontryaginDual.rootableByOfProfiniteTorsionFree` — the dual of a torsion-free profinite
  abelian group is divisible.

## References

* S. A. Morris, *Pontryagin Duality and the Structure of Locally Compact Abelian Groups*,
  Cambridge University Press, 1977, Chapter 5.
-/

public section

open Function Set Topology
open scoped Topology

namespace PontryaginDual

section Finite

variable {F : Type*} [CommGroup F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]

/-- Continuous characters of a finite discrete abelian group separate points. -/
theorem exists_apply_ne_one_of_finite {x : F} (hx : x ≠ 1) :
    ∃ χ : PontryaginDual F, χ x ≠ 1 := by
  obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity F Circle hx
  exact ⟨⟨(Units.coeHom Circle).comp ψ, continuous_of_discreteTopology⟩,
    fun h ↦ hψ (Units.ext h)⟩

/-- A finite discrete abelian group and its Pontryagin dual have the same cardinality. -/
theorem natCard_of_finite : Nat.card (PontryaginDual F) = Nat.card F := by
  let e : PontryaginDual F ≃ (F →* Circle) :=
    { toFun := ContinuousMonoidHom.toMonoidHom
      invFun := fun χ ↦ ⟨χ, continuous_of_discreteTopology⟩
      left_inv := fun χ ↦ PontryaginDual.ext fun _ ↦ rfl
      right_inv := fun χ ↦ MonoidHom.ext fun _ ↦ rfl }
  rw [Nat.card_congr (e.trans MonoidHom.toHomUnitsMulEquiv.toEquiv),
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity F Circle]

/-- Finite abelian biduality on continuous circle-valued characters. -/
theorem eval_bijective_of_finite : Bijective (eval (G := F)) := by
  let : CompactSpace F := Finite.compactSpace
  refine (Nat.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · exact eval_injective_of_separates fun _ ↦ exists_apply_ne_one_of_finite
  · rw [natCard_of_finite (F := PontryaginDual F), natCard_of_finite]

end Finite

/-- Circle-valued characters of a discrete abelian group separate points. -/
theorem exists_apply_ne_one_of_discrete {D : Type*} [CommGroup D] [TopologicalSpace D]
    [DiscreteTopology D] {x : D} (hx : x ≠ 1) : ∃ χ : PontryaginDual D, χ x ≠ 1 := by
  let S := Subgroup.zpowers x
  let y : S := ⟨x, Subgroup.mem_zpowers x⟩
  have hy : y ≠ 1 := fun h ↦ hx (congrArg Subtype.val h)
  have hsep : ∃ χ : PontryaginDual S, χ y ≠ 1 := by
    by_cases hfin : IsOfFinOrder x
    · have : Finite S := Finite.of_equiv _ (finEquivZPowers hfin)
      exact exists_apply_ne_one_of_finite hy
    · have : Infinite S := infinite_zpowers.mpr hfin
      have hgen : Subgroup.zpowers y = ⊤ := by
        rw [eq_top_iff]
        intro z _
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp z.property
        exact Subgroup.mem_zpowers_iff.mpr ⟨n, Subtype.ext hn⟩
      let e := intEquivOfZPowersEqTop y hgen
      let χ := TauCeti.circleEquivPontryaginDualInt (-(1 : Circle))
      let ψ : PontryaginDual S :=
        ⟨χ.toMonoidHom.comp e.symm.toMonoidHom, continuous_of_discreteTopology⟩
      refine ⟨ψ, ?_⟩
      -- The Pontryagin dual's function coercion hides the underlying monoid homomorphism.
      change χ (e.symm y) ≠ 1
      rw [intEquivOfZPowersEqTop_symm_self]
      simpa [χ] using Circle.neg_ne_self (1 : Circle)
  obtain ⟨χ, hχ⟩ := hsep
  let i := TauCeti.ContinuousMonoidHom.subgroupSubtype S
  obtain ⟨ψ, hψ⟩ := IsInducing.subtypeVal.pontryaginDualMap_surjective (f := i) χ
  have heq := DFunLike.congr_fun hψ y
  rw [map_apply, TauCeti.ContinuousMonoidHom.subgroupSubtype_apply] at heq
  exact ⟨ψ, heq ▸ hχ⟩

/-- Bidual evaluation on a discrete abelian group is injective. -/
theorem eval_injective_of_discrete {D : Type*} [CommGroup D] [TopologicalSpace D]
    [DiscreteTopology D] : Injective (eval (G := D)) :=
  eval_injective_of_separates fun _ ↦ exists_apply_ne_one_of_discrete

/-- A nonidentity element of a Hausdorff nonarchimedean abelian group is detected by a
continuous character. -/
theorem exists_apply_ne_one_of_nonarchimedean {G : Type*} [CommGroup G] [TopologicalSpace G]
    [T1Space G] [NonarchimedeanGroup G] {x : G} (hx : x ≠ 1) :
    ∃ χ : PontryaginDual G, χ x ≠ 1 := by
  obtain ⟨N, hN⟩ := NonarchimedeanGroup.is_nonarchimedean ({x}ᶜ : Set G)
    (isOpen_compl_singleton.mem_nhds (Ne.symm hx))
  let q := N.toSubgroup.quotientMkContinuousMonoidHom
  have hxN : (x : G ⧸ N.toSubgroup) ≠ 1 :=
    fun h ↦ hN ((QuotientGroup.eq_one_iff x).1 h) rfl
  obtain ⟨χ, hχ⟩ := exists_apply_ne_one_of_discrete hxN
  exact ⟨map q χ, by simpa [q] using hχ⟩

/-- Bidual evaluation on a weakly locally compact Hausdorff nonarchimedean abelian group
is injective. -/
theorem eval_injective_of_nonarchimedean {G : Type*} [CommGroup G] [TopologicalSpace G]
    [T1Space G] [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] :
    Injective (eval (G := G)) :=
  eval_injective_of_separates fun _ ↦ exists_apply_ne_one_of_nonarchimedean

/-- The Pontryagin dual of a compact nonarchimedean group is a torsion group. -/
theorem isMulTorsion_of_compactSpace_of_nonarchimedean {K : Type*} [Group K] [TopologicalSpace K]
    [CompactSpace K] [NonarchimedeanGroup K] : IsMulTorsion (PontryaginDual K) :=
  fun χ ↦ by
    obtain ⟨n, hn, hχ⟩ := isOfFinOrder_iff_pow_eq_one.mp
      (χ.toMonoidHom.isOfFinOrder_of_isOpen_ker χ.isOpen_ker_of_nonarchimedean)
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, PontryaginDual.ext fun x ↦ ?_⟩
    rw [one_apply]
    exact (pow_apply (F := K →ₜ* Circle) χ n x).trans
      (DFunLike.congr_fun hχ x)

section Compact

variable {K : Type*} [CommGroup K] [TopologicalSpace K]
  [CompactSpace K] [NonarchimedeanGroup K]

/-- A bidual character agrees with evaluation on a finite family of characters, by factoring
that family through a common finite quotient. -/
private theorem exists_eval_eq_on_finset (φ : PontryaginDual (PontryaginDual K))
    (S : Finset (PontryaginDual K)) : ∃ x : K, ∀ χ ∈ S, eval x χ = φ χ := by
  have hU : (⋂ χ ∈ S, (χ.ker : Set K)) ∈ 𝓝 (1 : K) :=
    (Filter.biInter_finset_mem S).2 fun χ _ ↦
      χ.isOpen_ker_of_nonarchimedean.mem_nhds χ.ker.one_mem
  obtain ⟨N, hN⟩ := NonarchimedeanGroup.is_nonarchimedean _ hU
  let q := N.toSubgroup.quotientMkContinuousMonoidHom
  have : Finite (K ⧸ N.toSubgroup) := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  obtain ⟨y, hy⟩ := eval_bijective_of_finite.2 (φ.comp (map q))
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  refine ⟨x, fun χ hχ ↦ ?_⟩
  have hker : N.toSubgroup ≤ χ.ker := fun z hz ↦ mem_iInter₂.mp (hN hz) χ hχ
  let ψ : PontryaginDual (K ⧸ N.toSubgroup) := χ.quotientLift N.toSubgroup hker
  have hψ : map q ψ = χ := by
    apply PontryaginDual.ext
    intro z
    calc
      map q ψ z = ψ (q z) := map_apply q ψ z
      _ = ψ (z : K ⧸ N.toSubgroup) :=
        congrArg ψ (N.toSubgroup.quotientMkContinuousMonoidHom_apply z)
      _ = χ z := ContinuousMonoidHom.quotientLift_mk χ N.toSubgroup hker z
  have heval : eval (x : K ⧸ N.toSubgroup) ψ = φ (map q ψ) :=
    DFunLike.congr_fun hy ψ
  calc
    eval x χ = map q ψ x := by rw [hψ, eval_apply]
    _ = ψ (x : K ⧸ N.toSubgroup) := by
      exact (map_apply q ψ x).trans
        (congrArg ψ (N.toSubgroup.quotientMkContinuousMonoidHom_apply x))
    _ = φ (map q ψ) := (eval_apply _ _).symm.trans heval
    _ = φ χ := congrArg φ hψ

/-- Every character of the dual of a compact nonarchimedean abelian group is evaluation at
a point. -/
theorem eval_surjective_of_compactSpace : Surjective (eval (G := K)) := by
  intro φ
  let t (χ : PontryaginDual K) := {x : K | eval x χ = φ χ}
  have hc (χ : PontryaginDual K) : IsClosed (t χ) := by
    simpa only [t, eval_apply] using
      isClosed_eq (map_continuous χ) (continuous_const (y := φ χ))
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty hc fun S ↦ by
    obtain ⟨x, hx⟩ := exists_eval_eq_on_finset φ S
    exact ⟨x, mem_iInter₂.2 hx⟩
  exact ⟨x, PontryaginDual.ext (mem_iInter.mp hx)⟩

/-- Evaluation is an isomorphism of topological groups for a profinite abelian group. -/
noncomputable def evalEquivOfProfinite [T1Space K] :
    K ≃ₜ* PontryaginDual (PontryaginDual K) :=
  let e := MulEquiv.ofBijective eval
    ⟨eval_injective_of_nonarchimedean, eval_surjective_of_compactSpace⟩
  { e with
    continuous_toFun := eval.continuous
    continuous_invFun := (e.toEquiv.toHomeomorphOfContinuousClosed eval.continuous
      eval.continuous.isClosedMap).symm.continuous }

/-- The forward map of the profinite biduality isomorphism is evaluation. -/
@[simp]
theorem coe_evalEquivOfProfinite [T1Space K] :
    ⇑(evalEquivOfProfinite : K ≃ₜ* _) = ⇑(eval (G := K)) := by
  -- The equivalence is built from the bijective evaluation map.
  rfl

/-- The biduality isomorphism sends an element to evaluation at that element. -/
theorem evalEquivOfProfinite_apply [T1Space K] (x : K) (χ : PontryaginDual K) :
    evalEquivOfProfinite x χ = χ x := by
  simp

/-- Evaluating a character at the inverse image of a bidual character recovers its value. -/
@[simp]
theorem apply_evalEquivOfProfinite_symm [T1Space K]
    (φ : PontryaginDual (PontryaginDual K)) (χ : PontryaginDual K) :
    χ ((evalEquivOfProfinite : K ≃ₜ* _).symm φ) = φ χ := by
  rw [← eval_apply ((evalEquivOfProfinite).symm φ) χ,
    ← coe_evalEquivOfProfinite, ContinuousMulEquiv.apply_symm_apply]

/-- Inverse biduality sends evaluation at an element back to that element. -/
@[simp]
theorem evalEquivOfProfinite_symm_eval [T1Space K] (x : K) :
    (evalEquivOfProfinite).symm (eval x) = x := by
  rw [← coe_evalEquivOfProfinite]
  exact (evalEquivOfProfinite).symm_apply_apply x

/-- Restriction along evaluation is injective when the original dual is compact and
nonarchimedean. -/
theorem map_eval_injective_of_compactSpace {G : Type*} [Monoid G] [TopologicalSpace G]
    [WeaklyLocallyCompactSpace G] [CompactSpace (PontryaginDual G)]
    [NonarchimedeanGroup (PontryaginDual G)] : Injective (map (eval (G := G))) := by
  intro a b hab
  obtain ⟨χ, rfl⟩ := eval_surjective_of_compactSpace a
  obtain ⟨ψ, rfl⟩ := eval_surjective_of_compactSpace b
  exact congrArg (eval (G := PontryaginDual G)) (by simpa only [map_eval_eval] using hab)

end Compact

/-- The dual of a torsion monoid is totally disconnected. -/
theorem _root_.IsMulTorsion.totallyDisconnectedSpace_pontryaginDual
    {D : Type*} [Monoid D] [TopologicalSpace D]
    (hD : IsMulTorsion D) :
    TotallyDisconnectedSpace (PontryaginDual D) := by
  refine ⟨fun s _ hs χ hχ ψ hψ ↦ PontryaginDual.ext fun x ↦ ?_⟩
  obtain ⟨n, hn, hx⟩ := isOfFinOrder_iff_pow_eq_one.mp (hD x)
  refine hs.constant_of_mapsTo (Circle.finite_setOf_pow_eq_one hn.ne').isDiscrete
    (continuous_eval_const (F := D →ₜ* Circle) x).continuousOn ?_ hχ hψ
  intro ξ _
  exact (_root_.map_pow ξ x n).symm.trans (hx ▸ _root_.map_one ξ)

/-- Every character of the compact dual of a discrete torsion group is evaluation. -/
theorem _root_.IsMulTorsion.pontryaginDualEval_surjective_of_discrete
    {D : Type*} [Group D] [TopologicalSpace D] [DiscreteTopology D] (hD : IsMulTorsion D) :
    Surjective (eval (G := D)) := by
  have : TotallyDisconnectedSpace (PontryaginDual D) :=
    hD.totallyDisconnectedSpace_pontryaginDual
  let S := (eval (G := D)).toMonoidHom.range
  let q := S.quotientMkContinuousMonoidHom
  have : DiscreteTopology (_ ⧸ S) := QuotientGroup.discreteTopology (isOpen_discrete _)
  -- A quotient character pulls back to a character killed by restriction along evaluation.
  -- That restriction is injective, so characters cannot distinguish any coset from the identity.
  intro x
  have hx : eval (q x) = 1 := by
    apply PontryaginDual.ext
    intro χ
    have h : map (eval (G := D)) (map q χ) = map (eval (G := D)) 1 := by
      apply PontryaginDual.ext
      intro d
      have hd : q (eval d) = 1 := by
        simp only [q, Subgroup.quotientMkContinuousMonoidHom_apply, QuotientGroup.eq_one_iff]
        exact ⟨d, rfl⟩
      simp [hd]
    simpa using DFunLike.congr_fun (map_eval_injective_of_compactSpace h) x
  have hxq := (injective_iff_map_eq_one eval).1 eval_injective_of_discrete (q x) hx
  simp only [q, Subgroup.quotientMkContinuousMonoidHom_apply, QuotientGroup.eq_one_iff] at hxq
  exact hxq

section Discrete

variable {D : Type*} [CommGroup D] [TopologicalSpace D] [DiscreteTopology D]

/-- Evaluation is an isomorphism of topological groups for a discrete abelian torsion group. -/
noncomputable def _root_.IsMulTorsion.pontryaginDualEvalEquivOfDiscrete (hD : IsMulTorsion D) :
    D ≃ₜ* PontryaginDual (PontryaginDual D) :=
  { MulEquiv.ofBijective eval
      ⟨eval_injective_of_discrete, hD.pontryaginDualEval_surjective_of_discrete⟩ with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

/-- The forward map of the discrete torsion biduality isomorphism is evaluation. -/
@[simp]
theorem _root_.IsMulTorsion.coe_pontryaginDualEvalEquivOfDiscrete (hD : IsMulTorsion D) :
    ⇑hD.pontryaginDualEvalEquivOfDiscrete = ⇑(eval (G := D)) := by
  -- The equivalence is built from the bijective evaluation map.
  rfl

/-- The biduality isomorphism sends an element to evaluation at that element. -/
theorem _root_.IsMulTorsion.pontryaginDualEvalEquivOfDiscrete_apply
    (hD : IsMulTorsion D) (x : D) (χ : PontryaginDual D) :
    hD.pontryaginDualEvalEquivOfDiscrete x χ = χ x := by
  simp

/-- Evaluating a character at the inverse image of a bidual character recovers its value. -/
@[simp]
theorem _root_.IsMulTorsion.apply_pontryaginDualEvalEquivOfDiscrete_symm (hD : IsMulTorsion D)
    (φ : PontryaginDual (PontryaginDual D)) (χ : PontryaginDual D) :
    χ (hD.pontryaginDualEvalEquivOfDiscrete.symm φ) = φ χ := by
  rw [← eval_apply (hD.pontryaginDualEvalEquivOfDiscrete.symm φ) χ,
    ← hD.coe_pontryaginDualEvalEquivOfDiscrete, ContinuousMulEquiv.apply_symm_apply]

/-- Inverse biduality sends evaluation at an element back to that element. -/
@[simp]
theorem _root_.IsMulTorsion.pontryaginDualEvalEquivOfDiscrete_symm_eval (hD : IsMulTorsion D)
    (x : D) : hD.pontryaginDualEvalEquivOfDiscrete.symm (eval x) = x := by
  rw [← hD.coe_pontryaginDualEvalEquivOfDiscrete]
  exact hD.pontryaginDualEvalEquivOfDiscrete.symm_apply_apply x


end Discrete

section Divisibility

variable {G : Type*} [Monoid G] [TopologicalSpace G]

/-- The Pontryagin dual of a divisible monoid is torsion-free. -/
theorem isMulTorsionFree_of_rootableBy [RootableBy G ℕ] :
    IsMulTorsionFree (PontryaginDual G) where
  eq_of_pow_eq_pow_of_commute {n} hn {χ ψ} _ h := PontryaginDual.ext fun x ↦ by
    obtain ⟨y, rfl⟩ := RootableBy.surjective_pow G ℕ hn x
    calc
      χ (y ^ n) = (χ ^ n) y :=
        (_root_.map_pow χ y n).trans (pow_apply (F := G →ₜ* Circle) χ n y).symm
      _ = (ψ ^ n) y := DFunLike.congr_fun h y
      _ = ψ (y ^ n) := (pow_apply (F := G →ₜ* Circle) ψ n y).trans (_root_.map_pow ψ y n).symm

variable {K : Type*} [CommGroup K] [TopologicalSpace K] [T1Space K]
  [CompactSpace K] [NonarchimedeanGroup K]

/-- The Pontryagin dual of a torsion-free profinite abelian group is divisible. -/
@[instance_reducible]
noncomputable def rootableByOfProfiniteTorsionFree [IsMulTorsionFree K] :
    RootableBy (PontryaginDual K) ℕ :=
  rootableByOfPowLeftSurj _ _ fun {n} hn χ ↦ by
    let f : K →ₜ* K := ⟨powMonoidHom n, continuous_id.pow n⟩
    let : HasUniqueRoots K := IsMulTorsionFree.hasUniqueRoots
    have hf : IsClosedEmbedding f := f.continuous.isClosedEmbedding (pow_left_injective hn)
    obtain ⟨ψ, hψ⟩ := hf.isOpenQuotientMap_pontryaginDualMap.surjective χ
    refine ⟨ψ, PontryaginDual.ext fun x ↦ ?_⟩
    calc
      (ψ ^ n) x = ψ x ^ n := pow_apply (F := K →ₜ* Circle) ψ n x
      _ = ψ (f x) := (_root_.map_pow ψ x n).symm
      _ = χ x := (map_apply f ψ x).symm.trans (DFunLike.congr_fun hψ x)

/-- A profinite abelian group is torsion-free exactly when its dual is divisible. -/
theorem nonempty_rootableBy_dual_iff_of_profinite :
    Nonempty (RootableBy (PontryaginDual K) ℕ) ↔ IsMulTorsionFree K := by
  constructor
  · rintro ⟨h⟩
    let : IsMulTorsionFree (PontryaginDual (PontryaginDual K)) := isMulTorsionFree_of_rootableBy
    exact eval_injective_of_nonarchimedean.isMulTorsionFree (eval (G := K)).toMonoidHom
  · intro h
    exact ⟨rootableByOfProfiniteTorsionFree⟩

/-- A discrete abelian group is divisible exactly when its dual is torsion-free. -/
theorem nonempty_rootableBy_iff_of_discrete {D : Type*}
    [CommGroup D] [TopologicalSpace D] [DiscreteTopology D] :
    Nonempty (RootableBy D ℕ) ↔ IsMulTorsionFree (PontryaginDual D) := by
  constructor
  · rintro ⟨h⟩
    exact isMulTorsionFree_of_rootableBy
  · intro h
    refine ⟨rootableByOfPowLeftSurj D ℕ fun {n} hn x ↦ ?_⟩
    by_contra hx
    let N := (powMonoidHom (α := D) n).range
    let q := N.quotientMkContinuousMonoidHom
    have : DiscreteTopology (D ⧸ N) := QuotientGroup.discreteTopology (isOpen_discrete _)
    have hq : q x ≠ 1 := by
      dsimp only [q]
      rw [Subgroup.quotientMkContinuousMonoidHom_apply]
      exact fun heq ↦ hx ((QuotientGroup.eq_one_iff x).mp heq)
    obtain ⟨χ, hχ⟩ := exists_apply_ne_one_of_discrete hq
    have hpow : map q χ ^ n = 1 := by
      apply PontryaginDual.ext
      intro y
      have hy : q (y ^ n) = 1 := by
        dsimp only [q]
        rw [Subgroup.quotientMkContinuousMonoidHom_apply, QuotientGroup.eq_one_iff]
        exact ⟨y, powMonoidHom_apply n y⟩
      calc
        (map q χ ^ n) y = (map q χ) (y ^ n) :=
          (pow_apply (F := D →ₜ* Circle) (map q χ) n y).trans (_root_.map_pow (map q χ) y n).symm
        _ = 1 := (map_apply q χ _).trans (hy ▸ _root_.map_one χ)
        _ = (1 : PontryaginDual D) y := (one_apply y).symm
    have hone : map q χ = 1 := (pow_eq_one_iff_left hn).mp hpow
    exact hχ ((map_apply q χ x).symm.trans (by rw [hone, one_apply]))

end Divisibility

end PontryaginDual
