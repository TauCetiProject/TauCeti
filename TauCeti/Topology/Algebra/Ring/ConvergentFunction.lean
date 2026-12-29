/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Topology.Algebra.Field

/-!
# The ring of functions converging along a filter

Let `l` be a filter on a type `T` and `L` a topological ring. The functions `T → L` which converge
along `l` form a subring `l.convergentSubring L` of `T → L`. When `l` is nontrivial and `L` is
Hausdorff, taking the limit is a ring homomorphism to `L`
(`Filter.convergentSubring.limRingHom`), split by the constant functions. For the neighbourhood
filter of a point `t₀` these are the functions continuous at `t₀`, and the limit is the value at
`t₀`.

A family of ring homomorphisms `x t : R →+* L` converging pointwise along `l` to `x₀ : R →+* L` is
the same as a ring homomorphism from `R` to `l.convergentSubring L`, with values `x t` and limit
`x₀` (`Filter.convergentSubring.lift`). So a construction over `R` can be specialized to the points
of such a family at once by carrying it to `l.convergentSubring L`.

Let `L` be a Hausdorff topological field. The functions with limit zero form a prime ideal, and the
localization at this ideal is the ring of germs along `l` of convergent functions: every element
is the image of a convergent function
(`Filter.convergentSubring.algebraMap_atPrime_surjective`), and two functions have the same image
exactly when they are eventually equal (`Filter.convergentSubring.algebraMap_atPrime_eq_iff`).

## Main definitions

* `Filter.convergentSubring`: the subring of functions `T → L` converging along `l`.
* `Filter.convergentSubring.limRingHom`: the limit, as a ring homomorphism.
* `Filter.convergentSubring.evalRingHom`: the value at a point.
* `Filter.convergentSubring.constRingHom`: the constant functions.
* `Filter.convergentSubring.lift`: the homomorphism given by a convergent family of homomorphisms.
-/

public section

open Topology

namespace Filter

variable {T : Type*} (l : Filter T) (L : Type*)

section Ring

variable [Ring L] [TopologicalSpace L] [IsTopologicalRing L]

/-- The subring of the functions `T → L` which converge along the filter `l`. The corresponding
submodule of module-valued functions is `Filter.convergentSubmodule`. -/
def convergentSubring : Subring (T → L) where
  carrier := {f | ∃ a, Tendsto f l (𝓝 a)}
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  one_mem' := ⟨1, tendsto_const_nhds⟩
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, ha.add hb⟩
  neg_mem' := fun ⟨a, ha⟩ ↦ ⟨-a, ha.neg⟩
  mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a * b, ha.mul hb⟩

variable {l L}

/-- A function belongs to `l.convergentSubring L` exactly when it converges along `l`. -/
@[simp]
theorem mem_convergentSubring {f : T → L} :
    f ∈ l.convergentSubring L ↔ ∃ a, Tendsto f l (𝓝 a) :=
  Iff.rfl

namespace convergentSubring

variable (l L) in
/-- The constant functions, as a ring homomorphism to `l.convergentSubring L`. -/
def constRingHom : L →+* l.convergentSubring L :=
  (Pi.constRingHom T L).codRestrict _ fun a ↦ mem_convergentSubring.mpr ⟨a, tendsto_const_nhds⟩

/-- A constant function takes its value everywhere. -/
@[simp]
theorem coe_constRingHom_apply (a : L) (t : T) : (constRingHom l L a : T → L) t = a :=
  (rfl)

variable (l L) in
/-- The value at `t : T`, as a ring homomorphism from `l.convergentSubring L`. -/
def evalRingHom (t : T) : l.convergentSubring L →+* L :=
  (Pi.evalRingHom (fun _ ↦ L) t).comp (l.convergentSubring L).subtype

/-- The homomorphism `evalRingHom l L t` sends a function to its value at `t`. -/
@[simp]
theorem evalRingHom_apply (t : T) (f : l.convergentSubring L) :
    evalRingHom l L t f = (f : T → L) t :=
  (rfl)

/-- Evaluation splits the inclusion of the constant functions. -/
@[simp]
theorem evalRingHom_comp_constRingHom (t : T) :
    (evalRingHom l L t).comp (constRingHom l L) = .id L :=
  RingHom.ext fun a ↦ by simp

variable [T2Space L] [l.NeBot]

variable (l L) in
/-- The limit along `l`, as a ring homomorphism from `l.convergentSubring L`. -/
noncomputable def limRingHom : l.convergentSubring L →+* L where
  toFun f := limUnder l (f : T → L)
  map_zero' := tendsto_const_nhds.limUnder_eq
  map_one' := tendsto_const_nhds.limUnder_eq
  map_add' f g :=
    ((tendsto_nhds_limUnder f.property).add (tendsto_nhds_limUnder g.property)).limUnder_eq
  map_mul' f g :=
    ((tendsto_nhds_limUnder f.property).mul (tendsto_nhds_limUnder g.property)).limUnder_eq

/-- A convergent function converges to its image under `limRingHom`. -/
theorem tendsto_limRingHom (f : l.convergentSubring L) :
    Tendsto (f : T → L) l (𝓝 (limRingHom l L f)) :=
  tendsto_nhds_limUnder f.property

/-- The homomorphism `limRingHom` sends a function to `a` exactly when the function converges
to `a`. -/
theorem limRingHom_eq_iff {f : l.convergentSubring L} {a : L} :
    limRingHom l L f = a ↔ Tendsto (f : T → L) l (𝓝 a) :=
  ⟨fun h ↦ h ▸ tendsto_limRingHom f, tendsto_nhds_unique (tendsto_limRingHom f)⟩

/-- The limit of a constant function is its value. -/
@[simp]
theorem limRingHom_constRingHom (a : L) : limRingHom l L (constRingHom l L a) = a :=
  limRingHom_eq_iff.mpr tendsto_const_nhds

/-- The limit splits the inclusion of the constant functions. -/
@[simp]
theorem limRingHom_comp_constRingHom : (limRingHom l L).comp (constRingHom l L) = .id L :=
  RingHom.ext limRingHom_constRingHom

/-- Every element of `L` is a limit, for instance of a constant function. -/
theorem limRingHom_surjective : Function.Surjective (limRingHom l L) := fun a ↦
  ⟨constRingHom l L a, limRingHom_constRingHom a⟩

section Lift

omit [T2Space L] [l.NeBot]

variable {R : Type*} [NonAssocSemiring R] {x : T → R →+* L} {x₀ : R →+* L}

/-- A family of ring homomorphisms `x t : R →+* L` converging pointwise along `l`, as a ring
homomorphism from `R` to the ring of convergent functions. -/
def lift (x : T → R →+* L) (x₀ : R →+* L) (hx : ∀ r, Tendsto (x · r) l (𝓝 (x₀ r))) :
    R →+* l.convergentSubring L :=
  (RingHom.pi x).codRestrict _ fun r ↦ mem_convergentSubring.mpr ⟨x₀ r, hx r⟩

/-- The value at `t` of `lift x x₀ hx r` is `x t r`. -/
@[simp]
theorem coe_lift_apply (hx : ∀ r, Tendsto (x · r) l (𝓝 (x₀ r))) (r : R) (t : T) :
    (lift x x₀ hx r : T → L) t = x t r :=
  (rfl)

/-- The members of a convergent family are recovered from `lift` by evaluation. -/
@[simp]
theorem evalRingHom_comp_lift (hx : ∀ r, Tendsto (x · r) l (𝓝 (x₀ r))) (t : T) :
    (evalRingHom l L t).comp (lift x x₀ hx) = x t :=
  RingHom.ext fun r ↦ by simp

/-- The limit of `lift x x₀ hx r` is `x₀ r`. -/
@[simp]
theorem limRingHom_lift [T2Space L] [l.NeBot] (hx : ∀ r, Tendsto (x · r) l (𝓝 (x₀ r))) (r : R) :
    limRingHom l L (lift x x₀ hx r) = x₀ r :=
  limRingHom_eq_iff.mpr (hx r)

/-- The limit of a convergent family is recovered from `lift` by taking the limit. -/
@[simp]
theorem limRingHom_comp_lift [T2Space L] [l.NeBot] (hx : ∀ r, Tendsto (x · r) l (𝓝 (x₀ r))) :
    (limRingHom l L).comp (lift x x₀ hx) = x₀ :=
  RingHom.ext (limRingHom_lift hx)

end Lift

/-- The convergent functions with limit zero form a prime ideal. -/
instance isPrime_ker_limRingHom [IsDomain L] : (RingHom.ker (limRingHom l L)).IsPrime :=
  RingHom.ker_isPrime _

/-- A convergent function whose limit is nonzero is eventually nonzero. -/
theorem eventually_ne_zero {f : l.convergentSubring L} (hf : limRingHom l L f ≠ 0) :
    ∀ᶠ t in l, (f : T → L) t ≠ 0 :=
  (tendsto_limRingHom f).eventually_ne hf

end convergentSubring

end Ring

/-! ### The local ring of germs of convergent functions -/

namespace convergentSubring

/-- Two convergent functions with values in a domain have the same image in the localization at the
ideal of functions with limit zero exactly when they are eventually equal. -/
theorem algebraMap_atPrime_eq_iff {l : Filter T} {L : Type*} [CommRing L] [IsDomain L]
    [TopologicalSpace L] [IsTopologicalRing L] [T2Space L] [l.NeBot] (O : Type*) [CommRing O]
    [Algebra (l.convergentSubring L) O]
    [IsLocalization.AtPrime O (RingHom.ker (limRingHom l L))] {f g : l.convergentSubring L} :
    algebraMap _ O f = algebraMap _ O g ↔ (f : T → L) =ᶠ[l] g := by
  classical
  rw [IsLocalization.eq_iff_exists (RingHom.ker (limRingHom l L)).primeCompl O]
  constructor
  · rintro ⟨c, hc⟩
    filter_upwards [eventually_ne_zero c.property] with t ht
    exact mul_left_cancel₀ ht (congrFun (congrArg Subtype.val hc) t)
  · intro h
    -- The indicator function of the set where `f = g` has limit one and equalizes `f` and `g`.
    have hc : Tendsto (fun t ↦ if (f : T → L) t = (g : T → L) t then (1 : L) else 0) l (𝓝 1) :=
      tendsto_const_nhds.congr' (h.mono fun t ht ↦ (ite_eq_left ht).symm)
    let c : l.convergentSubring L := ⟨_, 1, hc⟩
    have hc₁ : limRingHom l L c = 1 := limRingHom_eq_iff.mpr hc
    refine ⟨⟨c, by simp [Ideal.mem_primeCompl_iff, hc₁]⟩, Subtype.ext (funext fun t ↦ ?_)⟩
    by_cases ht : (f : T → L) t = (g : T → L) t <;> simp [c, ht]

/-- Every element of the localization at the ideal of functions with limit zero is the image of a
convergent function, when `L` is a topological field. -/
theorem algebraMap_atPrime_surjective {l : Filter T} {L : Type*} [Field L] [TopologicalSpace L]
    [IsTopologicalDivisionRing L] [T2Space L] [l.NeBot] (O : Type*) [CommRing O]
    [Algebra (l.convergentSubring L) O]
    [IsLocalization.AtPrime O (RingHom.ker (limRingHom l L))] :
    Function.Surjective (algebraMap (l.convergentSubring L) O) := by
  intro z
  obtain ⟨f, g, rfl⟩ := IsLocalization.exists_mk'_eq (RingHom.ker (limRingHom l L)).primeCompl z
  have hg : limRingHom l L g ≠ 0 := g.property
  -- The pointwise quotient converges, as `g` has a nonzero limit.
  let h : l.convergentSubring L :=
    ⟨fun t ↦ (f : T → L) t / (g : T → L) t, _,
      (tendsto_limRingHom f).div (tendsto_limRingHom (g : l.convergentSubring L)) hg⟩
  refine ⟨h, IsLocalization.eq_mk'_iff_mul_eq.mpr ?_⟩
  rw [← map_mul, algebraMap_atPrime_eq_iff]
  filter_upwards [eventually_ne_zero hg] with t ht
  exact div_mul_cancel₀ _ ht

end convergentSubring

end Filter
