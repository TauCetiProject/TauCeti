/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import TauCeti.CategoryTheory.Abelian.FinitisticDimension
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Module.ProjectiveCover.GeneratingIdempotents
import TauCeti.Algebra.Module.ProjectiveCover.Simple
import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.IdempotentLayer
import TauCeti.RingTheory.Idempotents.Corner.Local
import TauCeti.RingTheory.Idempotents.Corner.Opposite
import TauCeti.RingTheory.Idempotents.CyclicProjective
import TauCeti.RingTheory.Idempotents.Quotient.FinitisticDimension
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Jacobson.Semilocal
import TauCeti.RingTheory.TwoSidedIdeal.Operations

/-!
# The finitistic dimension of a standardly stratified ring

Let `R` be a semiprimary ring which is standardly stratified for a partial order on the `n` labels
of its simple modules. Then every left module of finite projective dimension has projective
dimension at most `2 * n - 2`, and so does every right module of finite projective dimension. The
modules need not be finitely generated. Since `R` may have infinite global dimension, this extends
the bound `2 * n - 2` for the global dimension of a quasihereditary ring.

The proof removes the labels one at a time, starting from a maximal one. The idempotent of this
label generates an ideal `J` which is projective as a left module, and passing from `R / J` to `R`
raises the finitistic dimension of either side by at most two. When one label is left, the
finitistic dimension is zero. The stratification is a condition on left modules, so the bounds for
the two sides use different theorems about `J`.

## Main results

* `IsPrestandardlyStratified.finitisticDimension_le_two_mul_natCard_sub_two`: the bound for left
  modules.
* `IsPrestandardlyStratified.finitisticDimension_mulOpposite_le_two_mul_natCard_sub_two`: the bound
  for right modules.

## References

* I. Ágoston, D. Happel, E. Lukács, L. Unger, [Finitistic dimension of standardly stratified
  algebras](https://doi.org/10.1080/00927870008826990), Comm. Algebra 28 (2000), 2745–2752,
  Theorem 2.1 and Theorem 3.1. There the algebras are finite dimensional and the stratification is
  by right modules. The proof of Theorem 3.1 uses proper costandard filtrations; here torsionless
  modules are used instead.
-/

public section

open CategoryTheory CategoryTheory.Abelian MulOpposite

namespace TauCeti.StratifiedAlgebras

universe u u' v w

section Step

variable {A : Type u} {B : Type u'} [Ring A] [Ring B]

private theorem finitisticDimension_eq_of_ringEquiv (f : A ≃+* B) :
    finitisticDimension (ModuleCat.{v} A) = finitisticDimension (ModuleCat.{v} B) :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv f).finitisticDimension_eq.symm

private theorem finitisticDimension_le_zero_of_subsingleton (A : Type u) [Ring A]
    [Subsingleton A] : finitisticDimension (ModuleCat.{v} A) ≤ 0 :=
  (finitisticDimension_le_iff _ _).mpr fun M _ ↦ by
    have := Module.subsingleton A M
    rw [(projectiveDimension_eq_bot_iff M).mpr (ModuleCat.isZero_of_subsingleton M)]
    exact bot_le

private theorem mem_span_op_singleton_iff (e : A) (x : Aᵐᵒᵖ) :
    x ∈ TwoSidedIdeal.span {op e} ↔ unop x ∈ (TwoSidedIdeal.span {e}).asIdeal := by
  have h := TwoSidedIdeal.unop_span {op e}
  rw [Set.image_singleton, unop_op] at h
  rw [TwoSidedIdeal.mem_asIdeal, ← h, TwoSidedIdeal.mem_unop_iff, op_unop]

variable {e : A} (he : IsIdempotentElem e) [IsLocalRing he.Corner] [IsSemiprimaryRing A]
  [Small.{v} A]
include he

/-- The bound for a ring from the bound for a quotient, for a surjection whose kernel is generated
by an idempotent and projective as a left ideal. -/
private theorem finitisticDimension_le_of_surjective {g : A →+* B} (hg : Function.Surjective g)
    (hker : RingHom.ker g = (TwoSidedIdeal.span {e}).asIdeal)
    [Module.Projective A (TwoSidedIdeal.span {e}).asIdeal] {d : ℕ}
    (hd : finitisticDimension (ModuleCat.{v} B) ≤ d) :
    finitisticDimension (ModuleCat.{v} A) ≤ (d + 2 : ℕ) := by
  refine he.finitisticDimension_le_add_two_of_projective ?_
  rwa [finitisticDimension_eq_of_ringEquiv
    ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hg))]

/-- The corresponding bound for the opposite rings. -/
private theorem finitisticDimension_mulOpposite_le_of_surjective {g : A →+* B}
    (hg : Function.Surjective g) (hker : RingHom.ker g = (TwoSidedIdeal.span {e}).asIdeal)
    [Module.Projective A (TwoSidedIdeal.span {e}).asIdeal] {d : ℕ}
    (hd : finitisticDimension (ModuleCat.{v} Bᵐᵒᵖ) ≤ d) :
    finitisticDimension (ModuleCat.{v} Aᵐᵒᵖ) ≤ (d + 2 : ℕ) := by
  have he' : IsIdempotentElem (op e) := he.op
  have := he.isLocalRing_corner_op
  have hmem := mem_span_op_singleton_iff e
  have hker' : RingHom.ker (RingHom.op g) = (TwoSidedIdeal.span {op e}).asIdeal := by
    ext x
    rw [TwoSidedIdeal.mem_asIdeal, hmem, ← hker, RingHom.mem_ker, RingHom.mem_ker]
    exact unop_eq_zero_iff _ |>.symm
  have := RingHomInvPair.of_ringEquiv (RingEquiv.opOp A)
  have := RingHomInvPair.of_ringEquiv (RingEquiv.opOp A).symm
  have : Module.Projective Aᵐᵒᵖᵐᵒᵖ (TwoSidedIdeal.span {op e} : TwoSidedIdeal Aᵐᵒᵖ) :=
    .of_equiv (σ := (RingEquiv.opOp A : A →+* Aᵐᵒᵖᵐᵒᵖ))
      (σ' := ((RingEquiv.opOp A).symm : Aᵐᵒᵖᵐᵒᵖ →+* A))
      ({ toFun := fun x ↦ ⟨op x, (hmem _).mpr x.property⟩
         invFun := fun x ↦ ⟨unop x, (hmem _).mp x.property⟩
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl
         left_inv := fun _ ↦ rfl
         right_inv := fun _ ↦ rfl } :
        (TwoSidedIdeal.span {e}).asIdeal ≃ₛₗ[(RingEquiv.opOp A : A →+* Aᵐᵒᵖᵐᵒᵖ)]
          (TwoSidedIdeal.span {op e} : TwoSidedIdeal Aᵐᵒᵖ))
  have : Small.{v} Aᵐᵒᵖ := small_of_injective unop_injective
  refine he'.finitisticDimension_le_add_two_of_projective_mulOpposite ?_
  rwa [finitisticDimension_eq_of_ringEquiv ((Ideal.quotEquivOfEq hker'.symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := RingHom.op g)
      (op_surjective.comp (hg.comp unop_surjective))))]

/-- The opposite of a semiprimary ring generated by an idempotent with a local corner has
finitistic dimension zero. -/
private theorem finitisticDimension_mulOpposite_le_zero
    (hspan : TwoSidedIdeal.span {e} = ⊤) : finitisticDimension (ModuleCat.{v} Aᵐᵒᵖ) ≤ 0 := by
  have := he.isLocalRing_corner_op
  have : Small.{v} Aᵐᵒᵖ := small_of_injective unop_injective
  refine he.op.finitisticDimension_le_zero_of_span_eq_top (top_le_iff.mp fun x _ ↦ ?_)
  rw [mem_span_op_singleton_iff, hspan]
  trivial

end Step

section Induction

variable {R : Type u} [Ring R] {I : Type w} {e : I → R}

/-- Enlarging a set of labels by `i` factors out the ideal generated by the image of `eᵢ`. -/
private theorem exists_surjective_ker_eq_span (U : Set I) (i : I) :
    ∃ g : (R ⧸ (TwoSidedIdeal.span (e '' U)).asIdeal) →+*
        (R ⧸ (TwoSidedIdeal.span (e '' insert i U)).asIdeal),
      Function.Surjective g ∧ RingHom.ker g = (TwoSidedIdeal.span
        {Ideal.Quotient.mk (TwoSidedIdeal.span (e '' U)).asIdeal (e i)}).asIdeal := by
  have hle : (TwoSidedIdeal.span (e '' U)).asIdeal ≤
      (TwoSidedIdeal.span (e '' insert i U)).asIdeal :=
    TwoSidedIdeal.asIdeal_le_asIdeal.mpr
      (TwoSidedIdeal.span_mono (Set.image_mono (Set.subset_insert i U)))
  refine ⟨Ideal.Quotient.factor hle, Ideal.Quotient.factor_surjective hle, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
      TwoSidedIdeal.mem_asIdeal] at hx
    rw [TwoSidedIdeal.mem_asIdeal, ← TwoSidedIdeal.mem_comap]
    refine TwoSidedIdeal.span_le.mpr ?_ hx
    rintro _ ⟨k, rfl | hk, rfl⟩
    · exact (TwoSidedIdeal.mem_comap _).mpr (TwoSidedIdeal.subset_span rfl)
    · rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr
        (TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span (Set.mem_image_of_mem e hk)))]
      exact TwoSidedIdeal.zero_mem _
  · rw [TwoSidedIdeal.asIdeal_span_singleton_le_iff, RingHom.mem_ker, Ideal.Quotient.factor_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact TwoSidedIdeal.mem_asIdeal.mpr
      (TwoSidedIdeal.subset_span (Set.mem_image_of_mem e (Set.mem_insert i U)))

/-- The radical of a quotient of a semiprimary ring is the image of the radical, so the quotient is
semiprimary. -/
private theorem isSemiprimaryRing_quotient [IsSemiprimaryRing R] (J : Ideal R) [J.IsTwoSided] :
    IsSemiprimaryRing (R ⧸ J) := by
  have hJ : Function.Surjective (Ideal.Quotient.mk J) := Ideal.Quotient.mk_surjective
  have := (Ideal.Quotient.mk J).isSemilocalRing_of_surjective hJ
  refine ⟨this.isSemisimpleRing, ?_⟩
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := R)
  refine ⟨n, le_bot_iff.mp ?_⟩
  rw [← (Ideal.Quotient.mk J).map_jacobson_of_surjective hJ]
  refine (Ideal.pow_map_le_map_pow_of_surjective hJ (Ring.jacobson R) n).trans ?_
  rw [hn, Submodule.zero_eq_bot, Ideal.map_bot]

/-- The corner of the image of an idempotent outside an ideal is local if the original corner is. -/
private theorem isLocalRing_corner_mk {a : R} (ha : IsIdempotentElem a) [IsLocalRing ha.Corner]
    {J : Ideal R} [J.IsTwoSided] (haJ : a ∉ J) :
    IsLocalRing (ha.map (Ideal.Quotient.mk J)).Corner := by
  have : Nontrivial (ha.map (Ideal.Quotient.mk J)).Corner :=
    ⟨1, 0, fun h ↦ haJ (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h))⟩
  let f : R →ₙ+* R ⧸ J := (Ideal.Quotient.mk J : R →+* R ⧸ J)
  exact IsLocalRing.of_surjective' (ha.cornerMap (ha.map (Ideal.Quotient.mk J)) f rfl)
    (ha.cornerMap_surjective _ f rfl Ideal.Quotient.mk_surjective)

variable [PartialOrder I] {D : LabelledCovers.{u, v} R I} [IsSemiprimaryRing R] [Small.{v} R]

/-- The bounds for the quotients by the ideals generated by the idempotents of upper sets, by
induction on the number of labels outside the upper set. -/
private theorem finitisticDimension_quotient_le (h : IsStandardlyStratified D)
    (he : ∀ i, IsIdempotentElem (e i)) (γ : ∀ i, D.P i ≃ₗ[R] Ideal.span {e i})
    (hloc : ∀ i, IsLocalRing (he i).Corner) (n : ℕ) (U : Set I) (hU : IsUpperSet U)
    (hn : Uᶜ.ncard = n + 1) :
    finitisticDimension (ModuleCat.{v} (R ⧸ (TwoSidedIdeal.span (e '' U)).asIdeal)) ≤
        (2 * n : ℕ) ∧
      finitisticDimension (ModuleCat.{v} (R ⧸ (TwoSidedIdeal.span (e '' U)).asIdeal)ᵐᵒᵖ) ≤
        (2 * n : ℕ) := by
  have := D.finite
  induction n using Nat.strong_induction_on generalizing U with | _ n ih
  -- Choose a maximal label `i` outside `U`, and factor out the ideal generated by its idempotent.
  obtain ⟨i, hi, hmax⟩ := Uᶜ.toFinite.exists_maximal
    (Set.nonempty_of_ncard_ne_zero (by rw [hn]; exact Nat.succ_ne_zero _))
  have hiU : Set.Ioi i ⊆ U := fun k hk ↦ by
    by_contra hkU
    exact hk.not_ge (hmax hkU hk.le)
  obtain ⟨g, hg, hker⟩ := exists_surjective_ker_eq_span (e := e) U i
  have := hloc i
  have hloc' := isLocalRing_corner_mk (he i) (J := (TwoSidedIdeal.span (e '' U)).asIdeal)
    fun hmem ↦ hi ((D.mem_span_image_iff he γ).mp (TwoSidedIdeal.mem_asIdeal.mp hmem))
  have := isSemiprimaryRing_quotient (TwoSidedIdeal.span (e '' U)).asIdeal
  have : Small.{v} (R ⧸ (TwoSidedIdeal.span (e '' U)).asIdeal) :=
    small_of_surjective Ideal.Quotient.mk_surjective
  have hcard : (insert i U)ᶜ.ncard = n := by
    rw [Set.insert_eq, Set.compl_union, Set.inter_comm, ← Set.sdiff_eq,
      Set.ncard_sdiff_singleton_of_mem hi, hn, Nat.add_sub_cancel]
  obtain _ | n := n
  · have htop : insert i U = Set.univ :=
      Set.compl_empty_iff.mp ((Set.ncard_eq_zero (Set.toFinite _)).mp hcard)
    have hspan : TwoSidedIdeal.span
        {Ideal.Quotient.mk (TwoSidedIdeal.span (e '' U)).asIdeal (e i)} = ⊤ := by
      refine top_le_iff.mp fun x _ ↦ TwoSidedIdeal.mem_asIdeal.mp (hker.le ?_)
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (g x)
      rw [RingHom.mem_ker, ← hr, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal, htop,
        Set.image_univ, D.span_range_eq_top he γ]
      trivial
    exact ⟨((he i).map _).finitisticDimension_le_zero_of_span_eq_top hspan,
      finitisticDimension_mulOpposite_le_zero ((he i).map _) hspan⟩
  · have := h.projective_asIdeal_span_mk he γ hU hiU
    have hU' : IsUpperSet (insert i U) := fun a b hab ha ↦ by
      obtain rfl | ha := ha
      · obtain rfl | hab := hab.eq_or_lt
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (hiU hab)
      · exact Set.mem_insert_of_mem _ (hU hab ha)
    obtain ⟨h₁, h₂⟩ := ih n n.lt_succ_self (insert i U) hU' hcard
    exact ⟨finitisticDimension_le_of_surjective _ hg hker h₁,
      finitisticDimension_mulOpposite_le_of_surjective _ hg hker h₂⟩

end Induction

section Bounds

variable {R : Type u} [Ring R] {I : Type w} [PartialOrder I] {D : LabelledCovers.{u, v} R I}
  [Small.{v} R]

/-- Both finitistic dimension bounds, obtained by choosing an idempotent for every label. -/
private theorem finitisticDimension_le_and_mulOpposite [IsSemiprimaryRing R]
    (h : IsStandardlyStratified D) :
    finitisticDimension (ModuleCat.{v} R) ≤ ((2 * Nat.card I - 2 : ℕ) : WithBot ℕ∞) ∧
      finitisticDimension (ModuleCat.{v} Rᵐᵒᵖ) ≤ ((2 * Nat.card I - 2 : ℕ) : WithBot ℕ∞) := by
  have := D.finite
  choose e he γ using fun i ↦ (D.cover i).exists_isIdempotentElem_linearEquiv
  let γ i := (γ i).some
  have hloc (i : I) : IsLocalRing (he i).Corner := by
    have := (D.cover i).isLocalRing_end
    have := (γ i).conjRingEquiv.isLocalRing
    exact (he i).isLocalRing_corner_of_isLocalRing_end
  cases isEmpty_or_nonempty I with
  | inl hI =>
    have htop := D.span_range_eq_top he γ
    rw [Set.range_eq_empty, le_bot_iff.mp (TwoSidedIdeal.span_le.mpr (Set.empty_subset _))] at htop
    have hR : Subsingleton R := subsingleton_of_forall_eq 0 fun x ↦
      (TwoSidedIdeal.mem_bot R).mp (htop.ge (TwoSidedIdeal.mem_top (x := x)))
    exact ⟨(finitisticDimension_le_zero_of_subsingleton R).trans (Nat.cast_nonneg _),
      (finitisticDimension_le_zero_of_subsingleton Rᵐᵒᵖ).trans (Nat.cast_nonneg _)⟩
  | inr hI =>
    have hcard : (∅ : Set I)ᶜ.ncard = (Nat.card I - 1) + 1 := by
      rw [Set.compl_empty, Set.ncard_univ, Nat.sub_add_cancel Nat.card_pos]
    obtain ⟨h₁, h₂⟩ := finitisticDimension_quotient_le h he γ hloc _ ∅ isUpperSet_empty hcard
    have hbot : (TwoSidedIdeal.span (e '' ∅)).asIdeal = ⊥ := by
      rw [Set.image_empty, le_bot_iff.mp (TwoSidedIdeal.span_le.mpr (Set.empty_subset _))]
      ext x
      rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_bot, Ideal.mem_bot]
    let f : R ⧸ (TwoSidedIdeal.span (e '' ∅)).asIdeal ≃+* R :=
      (Ideal.quotEquivOfEq hbot).trans (RingEquiv.quotientBot R)
    rw [finitisticDimension_eq_of_ringEquiv f, Nat.mul_sub_one] at h₁
    rw [finitisticDimension_eq_of_ringEquiv f.op, Nat.mul_sub_one] at h₂
    exact ⟨h₁, h₂⟩

/-- **The finitistic dimension of a standardly stratified ring.** Over a semiprimary ring which is
standardly stratified for a partial order on its `n` simple labels, every left module of finite
projective dimension has projective dimension at most `2 * n - 2`. Subtraction takes place in the
natural numbers, so the bound is zero for the empty labelling. -/
theorem IsPrestandardlyStratified.finitisticDimension_le_two_mul_natCard_sub_two
    [IsSemiprimaryRing R] (h : IsStandardlyStratified D) :
    finitisticDimension (ModuleCat.{v} R) ≤ ((2 * Nat.card I - 2 : ℕ) : WithBot ℕ∞) :=
  (finitisticDimension_le_and_mulOpposite h).left

/-- **The finitistic dimension of the opposite of a standardly stratified ring.** Over a semiprimary
ring which is standardly stratified for a partial order on its `n` simple labels, every right module
of finite projective dimension has projective dimension at most `2 * n - 2`. The stratification is
by left modules, and need not hold for the opposite ring. -/
theorem IsPrestandardlyStratified.finitisticDimension_mulOpposite_le_two_mul_natCard_sub_two
    [IsSemiprimaryRing R] (h : IsStandardlyStratified D) :
    finitisticDimension (ModuleCat.{v} Rᵐᵒᵖ) ≤ ((2 * Nat.card I - 2 : ℕ) : WithBot ℕ∞) :=
  (finitisticDimension_le_and_mulOpposite h).right

end Bounds

end TauCeti.StratifiedAlgebras
