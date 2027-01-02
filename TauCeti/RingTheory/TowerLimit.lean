/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic
public import TauCeti.RingTheory.Jacobson.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import TauCeti.CategoryTheory.Limits.Replete
import TauCeti.RingTheory.LocalRing.RingHom.Basic

/-!
# Limits of towers of rings

A tower of rings is a sequence `A₀ ← A₁ ← A₂ ← ⋯` of rings with transition homomorphisms
`τ n : A (n + 1) →+* A n`. A ring `R` with homomorphisms `π n : R →+* A n` is a limit of the tower
(`TauCeti.IsRingTowerLimit`) when the `π n` are compatible with the transitions and every
compatible sequence `(xₙ)` is `(π n r)` for exactly one `r : R`. The compatible sequences
themselves form such a limit, the subring `TauCeti.ringTowerLimit τ` of `∀ n, A n`. A limit
receives a unique ring homomorphism from every ring with compatible homomorphisms to the tower
(`TauCeti.IsRingTowerLimit.liftRingHom`), so two limits of one tower are isomorphic
(`TauCeti.IsRingTowerLimit.ringEquiv`).

An element of a limit is a unit exactly when all its images in the `Aₙ` are
(`TauCeti.IsRingTowerLimit.isUnit_iff_forall_isUnit_π`), since the inverses of the images are
compatible. The main result is unit reflection from a single term. Suppose every transition
reflects units (`IsLocalHom`). Then an element of the limit is a unit as soon as its image in some
`Aₙ`, for instance in `A₀`, is one (`TauCeti.IsRingTowerLimit.isUnit_iff_isUnit_π`). Hence every
projection `R → Aₙ` is a local homomorphism and its kernel lies in the Jacobson radical of `R`
(`TauCeti.IsRingTowerLimit.ker_le_jacobson`). This applies when every transition is surjective and
its kernel consists of nilpotent elements; the kernels need not be nilpotent ideals
(`TauCeti.IsRingTowerLimit.isUnit_iff_isUnit_π_of_isNilpotent_ker`). In particular every maximal
left ideal of `R` contains the kernel of `R → A₀` (`Ring.jacobson_le_of_isMaximal`), so every
residue field of a commutative limit is reached through `A₀`. This is what lets a bound on the
residue fibres of a complex over `A₀` control the residue fibres of a complex over the limit, in
the effectivity of compatible systems of perfect complexes.

The hypothesis must include the first transition `A₁ → A₀`. For a field `k` the tower
`k[t] ⧸ (tⁿ)` has limit `k[[t]]` and first term `A₀ = 0`; the kernel of `A₁ = k → A₀` contains
the non-nilpotent `1`, and `t` maps to a unit of `A₀` without being a unit of `k[[t]]`.

## Main definitions

* `TauCeti.IsRingTowerLimit τ π`: the homomorphisms `π n : R →+* A n` exhibit `R` as the limit of
  the tower with transitions `τ`.
* `TauCeti.ringTowerLimit τ`: the subring of compatible sequences, with projections
  `TauCeti.ringTowerLimit.π τ n`.
* `TauCeti.IsRingTowerLimit.lift`, `TauCeti.IsRingTowerLimit.liftRingHom`: the element with given
  compatible coordinates, and the ring homomorphism with given compatible components.
* `TauCeti.IsRingTowerLimit.ringEquiv`: the isomorphism between two limits of one tower.

## Main results

* `TauCeti.isRingTowerLimit_ringTowerLimit`: the compatible sequences form a limit.
* `TauCeti.IsRingTowerLimit.π_surjective`: surjective transitions give surjective projections.
* `TauCeti.IsRingTowerLimit.isUnit_iff_forall_isUnit_π`: an element of a limit is a unit exactly
  when its image in every `Aₙ` is.
* `TauCeti.IsRingTowerLimit.isUnit_iff_isUnit_π`: in a tower whose transitions reflect units, an
  element of the limit is a unit exactly when its image in `Aₙ` is.
* `TauCeti.IsRingTowerLimit.isLocalHom`: the projections of such a limit are local homomorphisms.
* `TauCeti.IsRingTowerLimit.ker_le_jacobson`: their kernels lie in the Jacobson radical.
* `TauCeti.IsRingTowerLimit.isUnit_iff_isUnit_π_of_isNilpotent_ker`,
  `TauCeti.IsRingTowerLimit.ker_le_jacobson_of_isNilpotent_ker`: the same for a tower of
  surjections whose kernels consist of nilpotent elements.

## References

* [Stacks Project, Tag 0CQG](https://stacks.math.columbia.edu/tag/0CQG), proof of
  Lemma 15.99.3: the kernel of `lim Aₙ → A₀` lies in the Jacobson radical.
-/

public section

namespace TauCeti

variable {A : ℕ → Type*} [∀ n, Ring (A n)] (τ : ∀ n, A (n + 1) →+* A n)

/-- The ring homomorphisms `π n : R →+* A n` exhibit `R` as the limit of the tower of rings with
transitions `τ n : A (n + 1) →+* A n`: they are compatible with the transitions, and every
compatible sequence `(xₙ)` is `(π n r)` for exactly one `r : R`. -/
structure IsRingTowerLimit {R : Type*} [Ring R] (π : ∀ n, R →+* A n) : Prop where
  /-- The projections are compatible with the transitions. -/
  comp_eq (n : ℕ) : (τ n).comp (π (n + 1)) = π n
  /-- Every compatible sequence is the sequence of coordinates of exactly one element. -/
  existsUnique (x : ∀ n, A n) (hx : ∀ n, τ n (x (n + 1)) = x n) : ∃! r : R, ∀ n, π n r = x n

/-- The compatible sequences of the tower of rings with transitions `τ n : A (n + 1) →+* A n`: the
subring of `∀ n, A n` of the `x` with `τ n (x (n + 1)) = x n` for every `n`. -/
def ringTowerLimit : Subring (∀ n, A n) where
  carrier := {x | ∀ n, τ n (x (n + 1)) = x n}
  mul_mem' hx hy n := by simp [hx n, hy n]
  one_mem' n := by simp
  add_mem' hx hy n := by simp [hx n, hy n]
  zero_mem' n := by simp
  neg_mem' hx n := by simp [hx n]

variable {τ} in
@[simp]
theorem mem_ringTowerLimit {x : ∀ n, A n} :
    x ∈ ringTowerLimit τ ↔ ∀ n, τ n (x (n + 1)) = x n :=
  Iff.rfl

/-- The projection of the compatible sequences to the `n`-th term of the tower. -/
def ringTowerLimit.π (n : ℕ) : ringTowerLimit τ →+* A n :=
  (Pi.evalRingHom A n).comp (ringTowerLimit τ).subtype

@[simp]
theorem ringTowerLimit.π_apply (n : ℕ) (x : ringTowerLimit τ) :
    ringTowerLimit.π τ n x = (x : ∀ n, A n) n :=
  (rfl)

/-- The compatible sequences form a limit of the tower. -/
theorem isRingTowerLimit_ringTowerLimit : IsRingTowerLimit τ (ringTowerLimit.π τ) where
  comp_eq n := RingHom.ext fun x => x.property n
  existsUnique x hx := ⟨⟨x, hx⟩, fun _ => rfl, fun _ hr => Subtype.ext (funext hr)⟩

namespace IsRingTowerLimit

variable {τ} {R : Type*} [Ring R] {π : ∀ n, R →+* A n} (h : IsRingTowerLimit τ π)
include h

theorem τ_π (n : ℕ) (r : R) : τ n (π (n + 1) r) = π n r :=
  RingHom.congr_fun (h.comp_eq n) r

/-- The kernels of the projections of a limit shrink along the tower: an element killed by `π m`
is killed by `π n` for every `n ≤ m`. -/
theorem π_eq_zero_of_le {n m : ℕ} (hnm : n ≤ m) {r : R} (hr : π m r = 0) : π n r = 0 := by
  induction m, hnm using Nat.le_induction with
  | base => exact hr
  | succ m _ ih => exact ih (by rw [← h.τ_π m r, hr, map_zero])

/-- An element of a limit is determined by its coordinates. -/
theorem ext {r s : R} (hrs : ∀ n, π n r = π n s) : r = s :=
  (h.existsUnique _ fun n => h.τ_π n s).unique hrs fun _ => rfl

theorem ext_iff {r s : R} : r = s ↔ ∀ n, π n r = π n s :=
  ⟨fun hrs _ => hrs ▸ rfl, h.ext⟩

/-- The element of a limit with given compatible coordinates. -/
noncomputable def lift (x : ∀ n, A n) (hx : ∀ n, τ n (x (n + 1)) = x n) : R :=
  (h.existsUnique x hx).exists.choose

@[simp]
theorem π_lift (x : ∀ n, A n) (hx : ∀ n, τ n (x (n + 1)) = x n) (n : ℕ) :
    π n (h.lift x hx) = x n :=
  (h.existsUnique x hx).exists.choose_spec n

theorem eq_lift {x : ∀ n, A n} (hx : ∀ n, τ n (x (n + 1)) = x n) {r : R}
    (hr : ∀ n, π n r = x n) : r = h.lift x hx :=
  h.ext fun n => by rw [hr, π_lift]

open CategoryTheory Limits in
/-- If all transitions of the tower are surjective, then so are the projections of its limit. -/
theorem π_surjective (hτ : ∀ n, Function.Surjective (τ n)) (n : ℕ) :
    Function.Surjective (π n) := fun a => by
  let F := Functor.ofOpSequence (X := A) fun m => TypeCat.ofHom (τ m)
  have hF (m : ℕ) : F.map (homOfLE m.le_succ).op = TypeCat.ofHom (τ m) :=
    Functor.ofOpSequence_map_homOfLE_succ _ m
  have hepi := IsReplete.epi_π_app (fun m => hF m ▸ (epi_iff_surjective _).2 (hτ m))
    (Types.limitConeIsLimit F) n
  obtain ⟨x, hx⟩ := (epi_iff_surjective _).1 hepi a
  let s := Types.isLimitEquivSections (Types.limitConeIsLimit F) x
  have hs (m : ℕ) : τ m (s.val ⟨m + 1⟩) = s.val ⟨m⟩ :=
    (ConcreteCategory.congr_hom (hF m) _).symm.trans
      (Functor.sections_property s (homOfLE m.le_succ).op)
  exact ⟨h.lift (fun m => s.val ⟨m⟩) hs, (h.π_lift _ hs n).trans <|
    (Types.isLimitEquivSections_apply _ _ x).trans hx⟩

section liftRingHom

variable {S : Type*} [NonAssocSemiring S] (f : ∀ n, S →+* A n)
  (hf : ∀ n, (τ n).comp (f (n + 1)) = f n)

/-- The ring homomorphism to a limit with given components compatible with the transitions: the
universal property of the limit. -/
noncomputable def liftRingHom : S →+* R where
  toFun s := h.lift (fun n => f n s) fun n => RingHom.congr_fun (hf n) s
  map_one' := h.ext fun n => by simp
  map_mul' a b := h.ext fun n => by simp
  map_zero' := h.ext fun n => by simp
  map_add' a b := h.ext fun n => by simp

@[simp]
theorem π_liftRingHom (n : ℕ) (s : S) : π n (h.liftRingHom f hf s) = f n s :=
  h.π_lift (fun n => f n s) (fun n => RingHom.congr_fun (hf n) s) n

@[simp]
theorem comp_liftRingHom (n : ℕ) : (π n).comp (h.liftRingHom f hf) = f n :=
  RingHom.ext (h.π_liftRingHom f hf n)

/-- Two ring homomorphisms to a limit agree when all their components agree. -/
theorem ringHom_ext {g g' : S →+* R} (hg : ∀ n, (π n).comp g = (π n).comp g') : g = g' :=
  RingHom.ext fun s => h.ext fun n => RingHom.congr_fun (hg n) s

theorem eq_liftRingHom {g : S →+* R} (hg : ∀ n, (π n).comp g = f n) :
    g = h.liftRingHom f hf :=
  h.ringHom_ext fun n => by rw [hg, comp_liftRingHom]

end liftRingHom

/-- Two limits of one tower of rings are isomorphic, compatibly with their projections. -/
noncomputable def ringEquiv {R' : Type*} [Ring R'] {π' : ∀ n, R' →+* A n}
    (h' : IsRingTowerLimit τ π') : R ≃+* R' :=
  RingEquiv.ofRingHom (h'.liftRingHom π h.comp_eq) (h.liftRingHom π' h'.comp_eq)
    (h'.ringHom_ext fun n => by rw [← RingHom.comp_assoc, comp_liftRingHom, comp_liftRingHom,
      RingHom.comp_id])
    (h.ringHom_ext fun n => by rw [← RingHom.comp_assoc, comp_liftRingHom, comp_liftRingHom,
      RingHom.comp_id])

@[simp]
theorem π_ringEquiv {R' : Type*} [Ring R'] {π' : ∀ n, R' →+* A n}
    (h' : IsRingTowerLimit τ π') (n : ℕ) (r : R) : π' n (h.ringEquiv h' r) = π n r :=
  h'.π_liftRingHom π h.comp_eq n r

@[simp]
theorem π_ringEquiv_symm {R' : Type*} [Ring R'] {π' : ∀ n, R' →+* A n}
    (h' : IsRingTowerLimit τ π') (n : ℕ) (r : R') : π n ((h.ringEquiv h').symm r) = π' n r :=
  h.π_liftRingHom π' h'.comp_eq n r

/-- An element of a limit is a unit exactly when all its coordinates are units. The transitions
need not reflect units. -/
theorem isUnit_iff_forall_isUnit_π {r : R} : IsUnit r ↔ ∀ n, IsUnit (π n r) := by
  refine ⟨fun hr n => hr.map (π n), fun hu => ?_⟩
  -- The inverses of the coordinates `π m r` are compatible, so they are the coordinates of an
  -- element `s`, which is then a two-sided inverse of `r`.
  have hinv (m : ℕ) : τ m ↑(hu (m + 1)).unit⁻¹ = ↑(hu m).unit⁻¹ := by
    refine (Units.inv_eq_of_mul_eq_one_left ?_).symm
    rw [IsUnit.unit_spec, ← h.τ_π m r, ← map_mul, IsUnit.val_inv_mul, map_one]
  let s := h.lift (fun m => ↑(hu m).unit⁻¹) hinv
  refine isUnit_iff_exists_and_exists.2 ⟨⟨s, h.ext fun m => ?_⟩, ⟨s, h.ext fun m => ?_⟩⟩
  · rw [map_mul, π_lift, IsUnit.mul_val_inv, map_one]
  · rw [map_mul, π_lift, IsUnit.val_inv_mul, map_one]

section Units

variable (hloc : ∀ n, IsLocalHom (τ n))
include hloc

/-- In a tower whose transitions reflect units, an element of the limit has a unit image in `Aₙ`
exactly when it has a unit image in `A₀`. -/
theorem isUnit_π_iff_isUnit_π_zero (n : ℕ) (r : R) : IsUnit (π n r) ↔ IsUnit (π 0 r) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← ih, ← h.τ_π n r, isUnit_map_iff (τ n)]

/-- **Unit reflection**: in a tower whose transitions reflect units, an element of the limit is a
unit exactly when its image in `Aₙ` is a unit, for any single `n`. The transitions need not be
surjective. -/
theorem isUnit_iff_isUnit_π (n : ℕ) (r : R) : IsUnit r ↔ IsUnit (π n r) :=
  ⟨fun hr => hr.map (π n), fun hr => h.isUnit_iff_forall_isUnit_π.2 fun m =>
    (h.isUnit_π_iff_isUnit_π_zero hloc m r).2 ((h.isUnit_π_iff_isUnit_π_zero hloc n r).1 hr)⟩

/-- The projections of the limit of a tower whose transitions reflect units are local
homomorphisms. -/
theorem isLocalHom (n : ℕ) : IsLocalHom (π n) where
  map_nonunit r := (h.isUnit_iff_isUnit_π hloc n r).2

/-- The kernel of each projection of the limit of a tower whose transitions reflect units lies in
the Jacobson radical of the limit. -/
theorem ker_le_jacobson (n : ℕ) : RingHom.ker (π n) ≤ Ring.jacobson R :=
  have := h.isLocalHom hloc n
  Ring.ker_le_jacobson_of_isLocalHom (π n)

end Units

section IsNilpotentKer

variable (hsurj : ∀ n, Function.Surjective (τ n)) (hnil : ∀ n x, τ n x = 0 → IsNilpotent x)
include hsurj hnil

/-- **Unit reflection** in a tower of surjections whose kernels consist of nilpotent elements: an
element of the limit is a unit exactly when its image in `Aₙ` is a unit. The kernels need not be
nilpotent ideals. -/
theorem isUnit_iff_isUnit_π_of_isNilpotent_ker (n : ℕ) (r : R) : IsUnit r ↔ IsUnit (π n r) :=
  h.isUnit_iff_isUnit_π
    (fun m => (τ m).isLocalHom_of_surjective_of_isNilpotent_ker (hsurj m) (hnil m)) n r

/-- In a tower of surjections whose kernels consist of nilpotent elements, the kernel of each
projection of the limit lies in the Jacobson radical of the limit. -/
theorem ker_le_jacobson_of_isNilpotent_ker (n : ℕ) : RingHom.ker (π n) ≤ Ring.jacobson R :=
  h.ker_le_jacobson
    (fun m => (τ m).isLocalHom_of_surjective_of_isNilpotent_ker (hsurj m) (hnil m)) n

end IsNilpotentKer

end IsRingTowerLimit

end TauCeti
