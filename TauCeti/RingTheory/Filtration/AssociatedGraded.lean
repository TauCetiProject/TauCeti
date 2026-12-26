/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.RingTheory.Filtration
public import TauCeti.RingTheory.Ideal.AssociatedGraded

/-!
# The associated graded module of an `I`-filtration

Let `I` be an ideal of a commutative ring `R` and `F` an `I`-filtration of an `R`-module `M`: a
decreasing sequence of submodules `F.N n` with `I • F.N n ≤ F.N (n + 1)` (Mathlib's
`Ideal.Filtration`). This file constructs its associated graded module
`gr_F M = ⨁ n, F.N n ⧸ F.N (n + 1)` on its native direct-sum carrier, as a graded module over
the associated graded ring `gr_I R = ⨁ n, I ^ n ⧸ I ^ (n + 1)` (`Ideal.AssociatedGraded`).
The scalar product of the class of `a ∈ I ^ i` in degree `i` and the class of `m ∈ F.N j` in
degree `j` is the class of `a • m` in degree `i + j`. The main example is the `I`-adic filtration
`I.stableFiltration ⊤`, with pieces `I ^ n M ⧸ I ^ (n + 1) M`; for `M = R` its associated graded
module is the regular module `gr_I R`.

If `F.N (n₀ + k) = I ^ k • F.N n₀` for all `k`, for instance when `F` is stable, then `gr_F M` is
generated over `gr_I R` by its pieces in degrees at most `n₀`; generating sets of the `F.N i`
for `i ≤ n₀` give generating sets of `gr_F M`. In particular `gr_F M` is a finite `gr_I R`-module
when `F` is stable and every `F.N i` is finitely generated, and the associated graded module of
a finite module for the `I`-adic filtration is finite over `gr_I R`, generated in degree zero;
for this it suffices that `M ⧸ I M` be finitely generated.
This is the finiteness behind the Hilbert polynomial of a finite module.

## Main definitions

* `Ideal.Filtration.GradedPiece F n`: the degree-`n` piece `F.N n ⧸ F.N (n + 1)`.
* `Ideal.Filtration.AssociatedGraded F`: the direct sum `⨁ n, F.N n ⧸ F.N (n + 1)`, a module
  over `gr_I R` (`Ideal.Filtration.instModuleAssociatedGraded`).
* `Ideal.Filtration.AssociatedGraded.mk F n`: the `R`-linear map sending `m ∈ F.N n` to its class
  in degree `n`.
* `Ideal.Filtration.AssociatedGraded.stableFiltrationTopEquiv I`: for `M = R`, the associated
  graded module of the `I`-adic filtration is `gr_I R`, as a `gr_I R`-module.

## Main results

* `Ideal.Filtration.smul_top_gr_eq_bot`: `I` kills every piece `F.N n ⧸ F.N (n + 1)`.
* `Ideal.Filtration.AssociatedGraded.mk_eq_zero_iff`: the class of `m ∈ F.N n` in degree `n`
  vanishes exactly when `m ∈ F.N (n + 1)`.
* `Ideal.Filtration.AssociatedGraded.mk_smul_mk`: the product rule `[a]_i • [m]_j = [a • m]_(i+j)`.
* `Ideal.Filtration.AssociatedGraded.span_biUnion_image_mk_eq_top`: if
  `F.N (n₀ + k) = I ^ k • F.N n₀` for all `k`, generating sets of `F.N i` for `i ≤ n₀` give a
  generating set of `gr_F M` over `gr_I R`.
* `Ideal.Filtration.Stable.finite_associatedGraded`: `gr_F M` is a finite `gr_I R`-module when `F`
  is stable and every `F.N i` is finitely generated.
* `Ideal.Filtration.AssociatedGraded.finite_stableFiltration`: the same for `I.stableFiltration N`
  with `N` finitely generated, with no assumption on `I`.
* `Ideal.Filtration.AssociatedGraded.finite_stableFiltration_top_of_finite_quotient`: the
  associated graded module of the `I`-adic filtration of `M` is finite over `gr_I R` as soon as
  `M ⧸ I M` is finitely generated.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Chapter 10, the
  graded module `G_a(M)` and Proposition 10.22.
* H. Matsumura, *Commutative Ring Theory*, §13.
* The Stacks project, Algebra, Sections 10.58 and 10.59.
-/

public section

open scoped DirectSum

universe u v

namespace Ideal.Filtration

variable {R : Type u} [CommRing R] {I : Ideal R} {M : Type v} [AddCommGroup M] [Module R M]
  (F : I.Filtration M)

/-- The degree-`n` piece `F.N n ⧸ F.N (n + 1)` of the associated graded module of an
`I`-filtration `F`. -/
abbrev GradedPiece (n : ℕ) : Type v :=
  ↥(F.N n) ⧸ Submodule.comap (F.N n).subtype (F.N (n + 1))

/-- The associated graded module `⨁ n, F.N n ⧸ F.N (n + 1)` of an `I`-filtration `F`, a module
over the associated graded ring `gr_I R`. -/
abbrev AssociatedGraded : Type v :=
  ⨁ n : ℕ, F.GradedPiece n

variable {F}

/-- The class of `m ∈ F.N n` in the degree-`n` piece vanishes exactly when `m ∈ F.N (n + 1)`. -/
theorem gradedPiece_mk_eq_zero_iff {n : ℕ} (m : ↥(F.N n)) :
    (Submodule.Quotient.mk m : F.GradedPiece n) = 0 ↔ (m : M) ∈ F.N (n + 1) := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]

variable (F) in
/-- `I` kills every graded piece `F.N i ⧸ F.N (i + 1)` of an `I`-filtration. -/
theorem smul_top_gr_eq_bot (i : ℕ) : I • (⊤ : Submodule R (F.GradedPiece i)) = ⊥ := by
  refine eq_bot_iff.2 (Submodule.smul_le.2 fun r hr x _ ↦ ?_)
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    rw [Submodule.mem_bot, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap]
    exact F.smul_le i (Submodule.smul_mem_smul hr x.property)

/-- An element of `I ^ i` moves `F.N j` into `F.N (i + j)`. -/
theorem smul_mem_add {i j : ℕ} {a : R} (ha : a ∈ I ^ i) {m : M} (hm : m ∈ F.N j) :
    a • m ∈ F.N (i + j) :=
  F.pow_smul_le i j (Submodule.smul_mem_smul ha hm)

private noncomputable def filteredSMul (F : I.Filtration M) (i j : ℕ) :
    ↥(I ^ i) →ₗ[R] ↥(F.N j) →ₗ[R] ↥(F.N (i + j)) :=
  LinearMap.mk₂ R (fun a m => ⟨(a : R) • (m : M), smul_mem_add a.property m.property⟩)
    (fun _ _ _ => Subtype.ext (add_smul _ _ _))
    (fun _ _ _ => Subtype.ext (smul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (smul_add _ _ _))
    (fun _ _ _ => Subtype.ext (smul_comm _ _ _))

private noncomputable def gradedPreSMul (F : I.Filtration M) (i j : ℕ) :
    ↥(I ^ i) →ₗ[R] ↥(F.N j) →ₗ[R] F.GradedPiece (i + j) :=
  (filteredSMul F i j).compr₂ (Submodule.mkQ _)

private theorem gradedPreSMul_apply (i j : ℕ) (a : ↥(I ^ i)) (m : ↥(F.N j)) :
    gradedPreSMul F i j a m =
      Submodule.Quotient.mk
        (⟨(a : R) • (m : M), smul_mem_add a.property m.property⟩ : ↥(F.N (i + j))) :=
  rfl

private theorem gradedPreSMul_ker_left (i j : ℕ) :
    Submodule.comap (I ^ i).subtype (I ^ (i + 1)) ≤ (gradedPreSMul F i j).ker := by
  intro a ha
  rw [Submodule.mem_comap, Submodule.subtype_apply] at ha
  rw [LinearMap.mem_ker]
  ext m
  rw [gradedPreSMul_apply, LinearMap.zero_apply, gradedPiece_mk_eq_zero_iff]
  have h := smul_mem_add (F := F) ha m.property
  rwa [Nat.add_right_comm] at h

private theorem gradedPreSMul_ker_right (i j : ℕ) :
    Submodule.comap (F.N j).subtype (F.N (j + 1)) ≤ (gradedPreSMul F i j).flip.ker := by
  intro m hm
  rw [Submodule.mem_comap, Submodule.subtype_apply] at hm
  rw [LinearMap.mem_ker]
  ext a
  rw [LinearMap.flip_apply, gradedPreSMul_apply, LinearMap.zero_apply,
    gradedPiece_mk_eq_zero_iff]
  exact smul_mem_add (i := i) (j := j + 1) a.property hm

variable (F) in
/-- The scalar multiplication
`I ^ i ⧸ I ^ (i + 1) × F.N j ⧸ F.N (j + 1) → F.N (i + j) ⧸ F.N (i + j + 1)` of a homogeneous
piece of `gr_I R` on a homogeneous piece of `gr_F M`, induced by the action of `R` on `M`. -/
noncomputable def gradedSMul (i j : ℕ) :
    I.GradedPiece i →ₗ[R] F.GradedPiece j →ₗ[R] F.GradedPiece (i + j) :=
  (gradedPreSMul F i j).liftQ₂ _ _ (gradedPreSMul_ker_left i j) (gradedPreSMul_ker_right i j)

/-- On representatives, the homogeneous scalar multiplication is induced by the action of `R`. -/
@[simp]
theorem gradedSMul_mk (i j : ℕ) (a : ↥(I ^ i)) (m : ↥(F.N j)) :
    gradedSMul F i j (Submodule.Quotient.mk a) (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk
        (⟨(a : R) • (m : M), smul_mem_add a.property m.property⟩ : ↥(F.N (i + j))) := by
  rw [gradedSMul, LinearMap.liftQ₂_mk, gradedPreSMul_apply]

private theorem gradedPiece_cast_mk {i j : ℕ} (h : i = j) (m : ↥(F.N i)) :
    cast (congrArg F.GradedPiece h) (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (⟨(m : M), h ▸ m.property⟩ : ↥(F.N j)) := by
  subst j
  rfl

private theorem gradedSMul_mk_eq_cast {i j k : ℕ} (h : i + j = k) (a : ↥(I ^ i))
    (m : ↥(F.N j)) (z : ↥(F.N k)) (hz : (a : R) • (m : M) = z) :
    cast (congrArg F.GradedPiece h)
        (gradedSMul F i j (Submodule.Quotient.mk a) (Submodule.Quotient.mk m)) =
      Submodule.Quotient.mk z := by
  rw [gradedSMul_mk, gradedPiece_cast_mk h]
  exact congrArg Submodule.Quotient.mk (Subtype.ext hz)

private theorem gradedOne_smul (k : ℕ) (m : F.GradedPiece k) :
    cast (congrArg F.GradedPiece (Nat.zero_add k)) (gradedSMul F 0 k (gradedOne I) m) = m := by
  induction m using Submodule.Quotient.induction_on with | _ m =>
  rw [← gradedAlgebraMap₀_one, gradedAlgebraMap₀_apply]
  exact gradedSMul_mk_eq_cast (Nat.zero_add k) _ m m (one_smul R (m : M))

private theorem gradedMul_smul (i j k : ℕ) (a : I.GradedPiece i) (b : I.GradedPiece j)
    (m : F.GradedPiece k) :
    cast (congrArg F.GradedPiece (Nat.add_assoc i j k))
        (gradedSMul F (i + j) k (gradedMul I i j a b) m) =
      gradedSMul F i (j + k) a (gradedSMul F j k b m) := by
  induction a using Submodule.Quotient.induction_on with | _ a =>
  induction b using Submodule.Quotient.induction_on with | _ b =>
  induction m using Submodule.Quotient.induction_on with | _ m =>
  rw [gradedMul_mk, gradedSMul_mk j k b m]
  conv_rhs => rw [gradedSMul_mk]
  exact gradedSMul_mk_eq_cast (Nat.add_assoc i j k) _ m _ (mul_smul (a : R) b (m : M))

/-- Homogeneous scalar multiplication supplies the `GSMul` structure on the pieces. -/
noncomputable instance gradedGSMul : GradedMonoid.GSMul I.GradedPiece F.GradedPiece where
  smul {i j} a m := gradedSMul F i j a m

/-- The graded scalar multiplication is `gradedSMul`. -/
@[simp]
theorem gradedGSMul_smul {i j : ℕ} (a : I.GradedPiece i) (m : F.GradedPiece j) :
    GradedMonoid.GSMul.smul a m = gradedSMul F i j a m :=
  rfl

/-- The homogeneous scalar multiplication is a graded action of the graded ring `gr_I R`. -/
noncomputable instance gradedGMulAction : GradedMonoid.GMulAction I.GradedPiece F.GradedPiece :=
  { gradedGSMul with
    one_smul := fun ⟨k, m⟩ => by
      apply Sigma.ext (Nat.zero_add k)
      apply heq_of_cast_eq (congrArg F.GradedPiece (Nat.zero_add k))
      -- Expose the `GOne` and `GSMul` fields as the named homogeneous operations.
      change cast _ (gradedSMul F 0 k (gradedOne I) m) = m
      exact gradedOne_smul k m
    mul_smul := fun ⟨i, a⟩ ⟨j, b⟩ ⟨k, m⟩ => by
      apply Sigma.ext (Nat.add_assoc i j k)
      apply heq_of_cast_eq (congrArg F.GradedPiece (Nat.add_assoc i j k))
      exact gradedMul_smul i j k a b m }

/-- Bilinearity of the homogeneous scalar multiplication makes the pieces of `gr_F M` a graded
module over the pieces of `gr_I R`. -/
noncomputable instance gradedGmodule : DirectSum.Gmodule I.GradedPiece F.GradedPiece :=
  { gradedGMulAction with
    smul_add := fun a m n => (gradedSMul F _ _ a).map_add m n
    smul_zero := fun a => (gradedSMul F _ _ a).map_zero
    add_smul := fun a b m => LinearMap.map_add₂ (gradedSMul F _ _) a b m
    zero_smul := fun m => LinearMap.map_zero₂ (gradedSMul F _ _) m }

/-- The associated graded module `gr_F M` is a module over the associated graded ring `gr_I R`. -/
noncomputable instance instModuleAssociatedGraded :
    Module I.AssociatedGraded F.AssociatedGraded :=
  DirectSum.Gmodule.module I.GradedPiece F.GradedPiece

namespace AssociatedGraded

variable (F) in
/-- The class in degree `n` of an element of `F.N n`. -/
noncomputable def mk (n : ℕ) : ↥(F.N n) →ₗ[R] F.AssociatedGraded :=
  DirectSum.lof R ℕ F.GradedPiece n ∘ₗ Submodule.mkQ _

/-- The class in degree `n` is the summand inclusion of the quotient class. -/
theorem mk_apply (n : ℕ) (m : ↥(F.N n)) :
    mk F n m = DirectSum.of F.GradedPiece n (Submodule.Quotient.mk m) :=
  (rfl)

/-- The class of `m ∈ F.N n` in degree `n` vanishes exactly when `m ∈ F.N (n + 1)`. -/
@[simp]
theorem mk_eq_zero_iff {n : ℕ} (m : ↥(F.N n)) : mk F n m = 0 ↔ (m : M) ∈ F.N (n + 1) := by
  rw [mk_apply, map_eq_zero_iff _ (DirectSum.of_injective n), gradedPiece_mk_eq_zero_iff]

/-- Two elements of `F.N n` have the same class in degree `n` exactly when they agree modulo
`F.N (n + 1)`. -/
theorem mk_eq_mk_iff {n : ℕ} (m m' : ↥(F.N n)) :
    mk F n m = mk F n m' ↔ (m : M) - m' ∈ F.N (n + 1) := by
  rw [← Submodule.coe_sub, ← mk_eq_zero_iff, map_sub, sub_eq_zero]

/-- The class of an element does not depend on how its degree is written. -/
theorem mk_congr {m n : ℕ} (h : m = n) (x : ↥(F.N m)) :
    mk F m x = mk F n ⟨(x : M), h ▸ x.property⟩ := by
  subst n
  rfl

/-- Induction on `gr_F M`: a property holding for `0` and for every homogeneous class, and
closed under addition, holds everywhere. -/
@[elab_as_elim]
theorem induction_on {motive : F.AssociatedGraded → Prop} (x : F.AssociatedGraded)
    (zero : motive 0) (mk : ∀ (n : ℕ) (m : ↥(F.N n)), motive (mk F n m))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  induction x using DirectSum.induction_on with
  | zero => exact zero
  | of n y =>
    induction y using Submodule.Quotient.induction_on with | _ m =>
    exact mk n m
  | add x y hx hy => exact add x y hx hy

/-- Two linear maps out of `gr_F M` agree once they agree on every homogeneous class. This applies
both to `R`-linear and to `gr_I R`-linear maps. -/
@[ext]
theorem linearMap_ext {S : Type*} [Semiring S] [Module S F.AssociatedGraded] {N : Type*}
    [AddCommMonoid N] [Module S N] {f g : F.AssociatedGraded →ₗ[S] N}
    (h : ∀ (n : ℕ) (m : ↥(F.N n)), f (mk F n m) = g (mk F n m)) : f = g :=
  LinearMap.ext fun x => by
    induction x using induction_on with
    | zero => rw [map_zero, map_zero]
    | mk n m => exact h n m
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **Product rule.** The class of `a ∈ I ^ i` in `gr_I R` times the class of `m ∈ F.N j` is the
class of `a • m` in degree `i + j`. -/
-- Not `@[simp]`: Mathlib's simp lemma `DirectSum.Gmodule.smul_def` unfolds the left side first.
theorem mk_smul_mk {i j : ℕ} (a : ↥(I ^ i)) (m : ↥(F.N j)) :
    Ideal.AssociatedGraded.mk I i a • mk F j m =
      mk F (i + j) ⟨(a : R) • (m : M), smul_mem_add a.property m.property⟩ := by
  rw [Ideal.AssociatedGraded.mk_apply, mk_apply, DirectSum.Gmodule.of_smul_of, gradedGSMul_smul,
    gradedSMul_mk, mk_apply]
  -- The degree `i +ᵥ j` of the graded action is `i + j`, for `ℕ` acting on itself by addition.
  rfl

private theorem algebraMap_smul (r : R) (x : F.AssociatedGraded) :
    algebraMap R I.AssociatedGraded r • x = r • x := by
  induction x using induction_on with
  | zero => rw [smul_zero, smul_zero]
  | mk n m =>
    rw [← Ideal.AssociatedGraded.mk_zero ⟨r, I.mem_pow_zero r⟩, mk_smul_mk,
      mk_congr (Nat.zero_add n), ← map_smul]
    -- Both sides are the class of the same vector `r • m`.
    rfl
  | add x y hx hy => rw [smul_add, smul_add, hx, hy]

/-- The scalar actions of `R` and of `gr_I R` on `gr_F M` are compatible. -/
instance : IsScalarTower R I.AssociatedGraded F.AssociatedGraded :=
  IsScalarTower.of_algebraMap_smul algebraMap_smul

/-- If `F.N (n₀ + k) = I ^ k • F.N n₀`, every class in degree `n₀ + k` is a `gr_I R`-combination
of classes in degree `n₀`. -/
private theorem mk_add_mem_span_range_mk {n₀ : ℕ} (h : ∀ k, F.N (n₀ + k) = I ^ k • F.N n₀)
    (k : ℕ) (m : ↥(F.N (n₀ + k))) :
    mk F (n₀ + k) m ∈ Submodule.span I.AssociatedGraded (Set.range (mk F n₀)) := by
  suffices ∀ x (hx : x ∈ I ^ k • F.N n₀),
      mk F (n₀ + k) ⟨x, (h k).ge hx⟩ ∈
        Submodule.span I.AssociatedGraded (Set.range (mk F n₀)) from
    this m ((h k).le m.property)
  intro x hx
  induction hx using Submodule.smul_induction_on' with
  | smul a ha y hy =>
    have e : mk F (n₀ + k) ⟨a • y, (h k).ge (Submodule.smul_mem_smul ha hy)⟩ =
        Ideal.AssociatedGraded.mk I k ⟨a, ha⟩ • mk F n₀ ⟨y, hy⟩ := by
      rw [mk_smul_mk, mk_congr (Nat.add_comm n₀ k)]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | add x hx y hy ihx ihy =>
    have e : mk F (n₀ + k) ⟨x + y, (h k).ge (add_mem hx hy)⟩ =
        mk F (n₀ + k) ⟨x, (h k).ge hx⟩ + mk F (n₀ + k) ⟨y, (h k).ge hy⟩ := by
      rw [← map_add]
      -- Both sides are the class of the same vector `x + y`.
      rfl
    rw [e]
    exact add_mem ihx ihy

/-- If `F.N (n₀ + k) = I ^ k • F.N n₀` for all `k`, a `gr_I R`-submodule of `gr_F M` containing
every class of degree at most `n₀` is everything. -/
private theorem eq_top_of_mk_mem {n₀ : ℕ} (h : ∀ k, F.N (n₀ + k) = I ^ k • F.N n₀)
    {S : Submodule I.AssociatedGraded F.AssociatedGraded}
    (hS : ∀ i ≤ n₀, ∀ m : ↥(F.N i), mk F i m ∈ S) : S = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x => ?_
  induction x using induction_on with
  | zero => exact S.zero_mem
  | add x y hx hy => exact S.add_mem hx hy
  | mk n m =>
    rcases le_or_gt n n₀ with hn | hn
    · exact hS n hn m
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn.le
      refine Submodule.span_le.2 ?_ (mk_add_mem_span_range_mk h k m)
      rintro _ ⟨m', rfl⟩
      exact hS n₀ le_rfl m'

/-- Classes of an `R`-generating set of `F.N i` generate every class in degree `i` over
`gr_I R`. -/
private theorem mk_mem_span_image {i : ℕ} {s : Set ↥(F.N i)} (hs : Submodule.span R s = ⊤)
    (m : ↥(F.N i)) : mk F i m ∈ Submodule.span I.AssociatedGraded (mk F i '' s) := by
  refine Submodule.span_le_restrictScalars R I.AssociatedGraded _ ?_
  rw [← Submodule.map_span, hs]
  exact Submodule.mem_map_of_mem Submodule.mem_top

/-- If `F.N (n₀ + k) = I ^ k • F.N n₀` for all `k`, for instance for a stable filtration, the
classes of generating sets of `F.N i` for `i ≤ n₀` generate `gr_F M` over `gr_I R`. -/
theorem span_biUnion_image_mk_eq_top {n₀ : ℕ} (h : ∀ k, F.N (n₀ + k) = I ^ k • F.N n₀)
    {s : ∀ i, Set ↥(F.N i)} (hs : ∀ i ≤ n₀, Submodule.span R (s i) = ⊤) :
    Submodule.span I.AssociatedGraded (⋃ i ≤ n₀, mk F i '' s i) = ⊤ := by
  refine eq_top_of_mk_mem h fun i hi m => ?_
  exact Submodule.span_mono (Set.subset_iUnion₂ (s := fun i (_ : i ≤ n₀) => mk F i '' s i) i hi)
    (mk_mem_span_image (hs i hi) m)

/-- If `F.N k = I ^ k • F.N 0` for all `k`, as for `I.stableFiltration N`, the classes in degree
zero of a generating set of `F.N 0` generate `gr_F M` over `gr_I R`. -/
theorem span_image_mk_zero_eq_top (h : ∀ k, F.N k = I ^ k • F.N 0) {s : Set ↥(F.N 0)}
    (hs : Submodule.span R s = ⊤) : Submodule.span I.AssociatedGraded (mk F 0 '' s) = ⊤ := by
  refine eq_top_of_mk_mem (n₀ := 0) (fun k => by rw [Nat.zero_add, h k]) fun i hi m => ?_
  obtain rfl := Nat.le_zero.1 hi
  exact mk_mem_span_image hs m

/-- If `F.N (n₀ + k) = I ^ k • F.N n₀` for all `k` and the `F.N i` with `i ≤ n₀` are finitely
generated, then `gr_F M` is a finite `gr_I R`-module. -/
theorem finite_of_pow_smul_eq {n₀ : ℕ} (h : ∀ k, F.N (n₀ + k) = I ^ k • F.N n₀)
    (hfg : ∀ i ≤ n₀, (F.N i).FG) : Module.Finite I.AssociatedGraded F.AssociatedGraded := by
  have (i : ℕ) : ∃ s : Set ↥(F.N i), s.Finite ∧ (i ≤ n₀ → Submodule.span R s = ⊤) := by
    by_cases hi : i ≤ n₀
    · have : Module.Finite R ↥(F.N i) := Module.Finite.iff_fg.2 (hfg i hi)
      obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := ↥(F.N i))
      exact ⟨s, s.finite_toSet, fun _ => hs⟩
    · exact ⟨∅, Set.finite_empty, fun h => absurd h hi⟩
  choose s hsfin hs using this
  exact ⟨Submodule.fg_def.2 ⟨_, (Set.finite_le_nat n₀).biUnion fun i _ => (hsfin i).image _,
    span_biUnion_image_mk_eq_top h hs⟩⟩

/-- For a finitely generated submodule `N`, the associated graded module of the stable
filtration `Iⁿ N` is a finite `gr_I R`-module. No finiteness of `I` is needed: it is generated by
the classes of generators of `N` in degree zero. -/
theorem finite_stableFiltration {N : Submodule R M} (hN : N.FG) :
    Module.Finite I.AssociatedGraded (I.stableFiltration N).AssociatedGraded :=
  finite_of_pow_smul_eq (n₀ := 0) (fun k => by simp) fun i hi => by
    simpa [Nat.le_zero.1 hi] using hN

/-- The associated graded module `⨁ n, Iⁿ M ⧸ Iⁿ⁺¹ M` is a finite `gr_I R`-module as soon as
`M ⧸ I M` is a finitely generated `R`-module (for instance when `M` is), even if `M` is not: it is
generated by its degree-zero piece `M ⧸ I M`. -/
instance finite_stableFiltration_top_of_finite_quotient
    [Module.Finite R (M ⧸ (I • ⊤ : Submodule R M))] :
    Module.Finite I.AssociatedGraded (I.stableFiltration (⊤ : Submodule R M)).AssociatedGraded := by
  set F := I.stableFiltration (⊤ : Submodule R M)
  -- The degree-zero piece is a quotient of `M ⧸ I M`, hence finitely generated.
  let f : M →ₗ[R] F.GradedPiece 0 :=
    Submodule.mkQ _ ∘ₗ LinearMap.codRestrict (F.N 0) LinearMap.id fun m => by simp [F]
  have hf : Function.Surjective ((I • ⊤ : Submodule R M).liftQ f fun m hm => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        gradedPiece_mk_eq_zero_iff]
      simpa [F] using hm) := by
    rintro ⟨m⟩
    exact ⟨Submodule.Quotient.mk (m : M), rfl⟩
  have : Module.Finite R (F.GradedPiece 0) := Module.Finite.of_surjective _ hf
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := F.GradedPiece 0)
  refine ⟨Submodule.fg_def.2 ⟨_, t.finite_toSet.image (DirectSum.lof R ℕ F.GradedPiece 0),
    eq_top_of_mk_mem (n₀ := 0) (fun k => by simp [F]) fun i hi m => ?_⟩⟩
  obtain rfl := Nat.le_zero.1 hi
  refine Submodule.span_le_restrictScalars R I.AssociatedGraded _ ?_
  rw [← Submodule.map_span, ht]
  exact Submodule.mem_map_of_mem Submodule.mem_top

section Regular

variable (I)

/-- For the regular module, the `n`-th step of the `I`-adic filtration is `I ^ n`. -/
theorem _root_.Ideal.stableFiltration_top_N (n : ℕ) :
    (I.stableFiltration (⊤ : Ideal R)).N n = I ^ n := by
  rw [stableFiltration_N, smul_eq_mul, Ideal.mul_top]

/-- The regular module and the ring have the same degree pieces in their adic filtrations. -/
noncomputable def gradedPieceTopEquiv (n : ℕ) :
    (I.stableFiltration (⊤ : Ideal R)).GradedPiece n ≃ₗ[R] I.GradedPiece n :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (stableFiltration_top_N I n)) <| by
    ext x
    simp

/-- The piece comparison preserves representatives. -/
@[simp]
theorem gradedPieceTopEquiv_mk (n : ℕ) (x : ↥((I.stableFiltration (⊤ : Ideal R)).N n)) :
    gradedPieceTopEquiv I n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨(x : R), stableFiltration_top_N I n ▸ x.property⟩ :=
  (rfl)

/-- The inverse piece comparison preserves representatives. -/
@[simp]
theorem gradedPieceTopEquiv_symm_mk (n : ℕ) (x : ↥(I ^ n)) :
    (gradedPieceTopEquiv I n).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨(x : R), (stableFiltration_top_N I n).symm ▸ x.property⟩ := by
  rw [LinearEquiv.symm_apply_eq, gradedPieceTopEquiv_mk]

/-- The graded action on the regular module is graded multiplication. -/
theorem gradedPieceTopEquiv_gradedSMul (i j : ℕ) (a : I.GradedPiece i)
    (x : (I.stableFiltration (⊤ : Ideal R)).GradedPiece j) :
    gradedPieceTopEquiv I (i + j) (gradedSMul _ i j a x) =
      gradedMul I i j a (gradedPieceTopEquiv I j x) := by
  induction a using Submodule.Quotient.induction_on with | _ a =>
  induction x using Submodule.Quotient.induction_on with | _ x =>
  rw [gradedSMul_mk, gradedPieceTopEquiv_mk, gradedPieceTopEquiv_mk, gradedMul_mk]
  -- In the regular module, `a • x` is the product `a * x`.
  rfl

private noncomputable def gradedTopLinearEquiv :
    (I.stableFiltration (⊤ : Ideal R)).AssociatedGraded ≃ₗ[R] I.AssociatedGraded :=
  DFinsupp.mapRange.linearEquiv (gradedPieceTopEquiv I)

private theorem gradedTopLinearEquiv_of (j : ℕ)
    (b : (I.stableFiltration (⊤ : Ideal R)).GradedPiece j) :
    gradedTopLinearEquiv I (DirectSum.of _ j b) =
      DirectSum.of I.GradedPiece j (gradedPieceTopEquiv I j b) :=
  DFinsupp.mapRange_single (hf := fun i => (gradedPieceTopEquiv I i).map_zero)

private theorem gradedTopLinearEquiv_smul (g : I.AssociatedGraded)
    (x : (I.stableFiltration (⊤ : Ideal R)).AssociatedGraded) :
    gradedTopLinearEquiv I (g • x) = g * gradedTopLinearEquiv I x := by
  induction g using DirectSum.induction_on with
  | zero => rw [zero_smul, map_zero, zero_mul]
  | add g g' hg hg' => rw [add_smul, map_add, hg, hg', add_mul]
  | of i a =>
    induction x using DirectSum.induction_on with
    | zero => rw [smul_zero, map_zero, mul_zero]
    | add x x' hx hx' => rw [smul_add, map_add, hx, hx', map_add, mul_add]
    | of j b =>
      rw [DirectSum.Gmodule.of_smul_of, gradedTopLinearEquiv_of, gradedTopLinearEquiv_of,
        DirectSum.of_mul_of, gradedGMul_mul, gradedGSMul_smul]
      exact congrArg (DirectSum.of I.GradedPiece (i + j))
        (gradedPieceTopEquiv_gradedSMul I i j a b)

/-- For `M = R`, the associated graded module of the `I`-adic filtration `Iⁿ` is the associated
graded ring `gr_I R`, as a module over itself. -/
noncomputable def stableFiltrationTopEquiv :
    (I.stableFiltration (⊤ : Ideal R)).AssociatedGraded ≃ₗ[I.AssociatedGraded]
      I.AssociatedGraded :=
  { gradedTopLinearEquiv I with
    map_smul' := gradedTopLinearEquiv_smul I }

/-- The regular module comparison acts on each coordinate by the piece comparison. -/
theorem stableFiltrationTopEquiv_apply
    (x : (I.stableFiltration (⊤ : Ideal R)).AssociatedGraded) (n : ℕ) :
    stableFiltrationTopEquiv I x n = gradedPieceTopEquiv I n (x n) :=
  (rfl)

/-- The comparison `stableFiltrationTopEquiv` sends the class of `x ∈ Iⁿ` in degree `n` of the
associated graded module to its class in degree `n` of `gr_I R`. -/
@[simp]
theorem stableFiltrationTopEquiv_mk (n : ℕ) (x : ↥((I.stableFiltration (⊤ : Ideal R)).N n)) :
    stableFiltrationTopEquiv I (mk _ n x) =
      Ideal.AssociatedGraded.mk I n ⟨(x : R), stableFiltration_top_N I n ▸ x.property⟩ := by
  rw [mk_apply, Ideal.AssociatedGraded.mk_apply]
  exact gradedTopLinearEquiv_of I n _

/-- The inverse of `stableFiltrationTopEquiv` sends the class of `x ∈ I ^ n` in degree `n` of
`gr_I R` to its class in degree `n` of the associated graded module. -/
@[simp]
theorem stableFiltrationTopEquiv_symm_mk (n : ℕ) (x : ↥(I ^ n)) :
    (stableFiltrationTopEquiv I).symm (Ideal.AssociatedGraded.mk I n x) =
      mk _ n ⟨(x : R), (stableFiltration_top_N I n).symm ▸ x.property⟩ := by
  rw [LinearEquiv.symm_apply_eq, stableFiltrationTopEquiv_mk]

end Regular

end AssociatedGraded

/-- The associated graded module of a stable `I`-filtration by finitely generated submodules is a
finite module over `gr_I R`. -/
theorem Stable.finite_associatedGraded {F : I.Filtration M} (hF : F.Stable)
    (hfg : ∀ i, (F.N i).FG) : Module.Finite I.AssociatedGraded F.AssociatedGraded := by
  obtain ⟨n₀, h⟩ := hF.exists_pow_smul_eq
  exact AssociatedGraded.finite_of_pow_smul_eq h fun i _ => hfg i

end Ideal.Filtration
