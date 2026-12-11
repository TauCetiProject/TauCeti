/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.RingTheory.Polynomial.FamilyLimit.Basic
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Inverse limits of module quotients along a family of polynomials

For a family of polynomials `g : ι → R[X]` and an `R[X]`-module `N`, the *polynomial-family limit*
of `N` is the module `TauCeti.PolyFamilyLimitModule g N = lim_i N/(g i)N` of families
`x i ∈ N/(g i)N` that are compatible with every reduction map: whenever `g i ∣ g j`, reducing `x j`
modulo `g i` gives `x i`. It is a module over the polynomial-family limit
`TauCeti.PolyFamilyLimit g = lim_i R[X]/(g i)`, which acts coordinatewise: each `R[X]/(g i)` acts
on `N/(g i)N`. This action extends that of `R[X]` through `TauCeti.PolyFamilyLimit.fromPoly`.

For an `R`-module `M`, Mathlib's polynomial module `M[q] = PolynomialModule R M` and the family of
products of cyclotomic polynomials of orders in a set `S`, this is Habiro's completion `M[q]^S` of
the polynomial module.

## Main definitions

* `TauCeti.polyFamilyModuleCompat g N`: the submodule of compatible families in `∏ i, N/(g i)N`.
* `TauCeti.PolyFamilyLimitModule g N`: the limit `lim_i N/(g i)N`.
* `TauCeti.PolyFamilyLimitModule.proj i`: the projection to `N/(g i)N`.
* `TauCeti.PolyFamilyLimitModule.of g N`: the map `N → lim_i N/(g i)N` sending an element to its
  family of residues.
* The `TauCeti.PolyFamilyLimit g`-module structure on `TauCeti.PolyFamilyLimitModule g N`, built
  from the action of `AdjoinRoot f = R[X]/(f)` on `N/(f)N`.

## Main results

* `Submodule.span_singleton_smul_le_of_dvd`: for `b ∣ a`, the submodule `(a)P` lies in `(b)P`; this
  gives the reductions `N/(g j)N → N/(g i)N` for `g i ∣ g j`.
* `AdjoinRoot.mk_smul`, `AdjoinRoot.factor_smul`: the class of `p` in `R[X]/(f)` acts on `N/(f)N`
  as `p`, and the reductions are semilinear over `AdjoinRoot.algHomOfDvd`.

* `TauCeti.PolyFamilyLimitModule.ext`: an element is determined by its projections.
* `TauCeti.PolyFamilyLimitModule.factor_proj`: the transition equation of the projections.
* `TauCeti.PolyFamilyLimitModule.of_mem_ker_proj_iff`,
  `TauCeti.PolyFamilyLimitModule.proj_surjective`: the image of `n` lies in the kernel of the
  projection to `N/(g i)N` exactly when `n ∈ (g i)N`, and every projection is surjective.
* `TauCeti.PolyFamilyLimitModule.proj_smul`: the polynomial-family limit acts coordinatewise.
* `TauCeti.PolyFamilyLimitModule.fromPoly_smul`: its action extends that of `R[X]`.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §7.3.
-/

public section

open Polynomial

namespace Submodule

/-- For `b ∣ a`, the submodule `(a)P` lies in `(b)P`. -/
theorem span_singleton_smul_le_of_dvd {A M : Type*} [Semiring A] [AddCommMonoid M]
    [Module A M] {a b : A} (h : b ∣ a) (P : Submodule A M) :
    Ideal.span {a} • P ≤ Ideal.span {b} • P := by
  obtain ⟨c, rfl⟩ := h
  refine smul_le.2 fun r hr n hn ↦ ?_
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hr
  rw [mul_smul, mul_smul]
  exact smul_mem _ s (smul_mem_smul (Ideal.mem_span_singleton_self b) (P.smul_mem c hn))

end Submodule

namespace AdjoinRoot

variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R[X] N]

/-- The quotient `R[X]/(f)` acts on `N/(f)N`, through Mathlib's action of `R[X]/I` on `N/IN`. -/
noncomputable instance instModuleQuotientSMulTop (f : R[X]) :
    Module (AdjoinRoot f) (N ⧸ (Ideal.span {f} • ⊤ : Submodule R[X] N)) :=
  inferInstanceAs (Module (R[X] ⧸ Ideal.span {f}) _)

/-- The class of `p` in `R[X]/(f)` acts on `N/(f)N` as `p`. -/
@[simp]
theorem mk_smul (f p : R[X]) (y : N ⧸ (Ideal.span {f} • ⊤ : Submodule R[X] N)) :
    mk f p • y = p • y := by
  induction y using Submodule.Quotient.induction_on with
  | H n => rfl

/-- For `g ∣ f`, the reduction `N/(f)N → N/(g)N` is semilinear over the reduction
`AdjoinRoot.algHomOfDvd : R[X]/(f) → R[X]/(g)`. -/
theorem factor_smul {f g : R[X]} (h : g ∣ f) (c : AdjoinRoot f)
    (y : N ⧸ (Ideal.span {f} • ⊤ : Submodule R[X] N)) :
    Submodule.factor (Submodule.span_singleton_smul_le_of_dvd h ⊤) (c • y) =
      algHomOfDvd R f g h c • Submodule.factor (Submodule.span_singleton_smul_le_of_dvd h ⊤) y := by
  induction c using AdjoinRoot.induction_on with
  | ih p => rw [mk_smul, map_smul, algHomOfDvd_mk, mk_smul]

end AdjoinRoot

namespace TauCeti

variable {R : Type*} {ι : Type*}

section Ring

variable [Ring R] (g : ι → R[X]) (N : Type*) [AddCommGroup N] [Module R[X] N]

/-- The compatible families in `∏ i, N/(g i)N`: those `x` for which, whenever `g i ∣ g j`, the
reduction from the quotient by `g j` to the quotient by `g i` sends `x j` to `x i`. -/
def polyFamilyModuleCompat :
    Submodule R[X] (∀ i, N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)) where
  carrier := {x | ∀ (i j : ι) (h : g i ∣ g j),
    Submodule.factor (Submodule.span_singleton_smul_le_of_dvd h ⊤) (x j) = x i}
  add_mem' hx hy i j h := by simp only [Pi.add_apply, map_add, hx i j h, hy i j h]
  zero_mem' i j h := by simp only [Pi.zero_apply, map_zero]
  smul_mem' c x hx i j h := by simp only [Pi.smul_apply, map_smul, hx i j h]

variable {g N} in
theorem mem_polyFamilyModuleCompat {x : ∀ i, N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)} :
    x ∈ polyFamilyModuleCompat g N ↔ ∀ (i j : ι) (h : g i ∣ g j),
      Submodule.factor (Submodule.span_singleton_smul_le_of_dvd h ⊤) (x j) = x i :=
  Iff.rfl

/-- The polynomial-family limit `lim_i N/(g i)N` of an `R[X]`-module `N`: the module of families
of residues compatible with the reductions along divisibility in the family `g`. -/
abbrev PolyFamilyLimitModule := ↥(polyFamilyModuleCompat g N)

namespace PolyFamilyLimitModule

variable {g N}

/-- The projection `lim_i N/(g i)N → N/(g i)N` to the coordinate indexed by `i`. -/
noncomputable def proj (i : ι) :
    PolyFamilyLimitModule g N →ₗ[R[X]] N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N) :=
  (LinearMap.proj i).comp (polyFamilyModuleCompat g N).subtype

theorem proj_apply (i : ι) (x : PolyFamilyLimitModule g N) :
    proj i x = (x : ∀ i, N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)) i :=
  (rfl)

@[simp]
theorem proj_mk (i : ι) (x : ∀ i, N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N))
    (hx : x ∈ polyFamilyModuleCompat g N) :
    proj i (⟨x, hx⟩ : PolyFamilyLimitModule g N) = x i :=
  (rfl)

/-- The transition equation: for `g i ∣ g j`, reducing the coordinate at `j` modulo `g i` gives
the coordinate at `i`. -/
@[simp]
theorem factor_proj {i j : ι} (hij : g i ∣ g j) (x : PolyFamilyLimitModule g N) :
    Submodule.factor (Submodule.span_singleton_smul_le_of_dvd hij ⊤) (proj j x) = proj i x :=
  mem_polyFamilyModuleCompat.mp x.property i j hij

/-- An element of the limit is determined by its projections. -/
@[ext]
theorem ext {x y : PolyFamilyLimitModule g N} (hxy : ∀ i, proj i x = proj i y) : x = y :=
  Subtype.ext (funext hxy)

variable (g N) in
/-- The map `N → lim_i N/(g i)N` sending an element to its family of residues. -/
noncomputable def of : N →ₗ[R[X]] PolyFamilyLimitModule g N :=
  (LinearMap.pi fun i ↦ (Ideal.span {g i} • ⊤ : Submodule R[X] N).mkQ).codRestrict _
    fun n i j _ ↦ by simp

@[simp]
theorem proj_of (i : ι) (n : N) :
    proj i (of g N n) = Submodule.Quotient.mk (p := Ideal.span {g i} • ⊤) n :=
  (rfl)

/-- The image of `n` lies in the kernel of the projection to `N/(g i)N` exactly when
`n ∈ (g i)N`. -/
theorem of_mem_ker_proj_iff (i : ι) {n : N} :
    of g N n ∈ LinearMap.ker (proj i) ↔ n ∈ (Ideal.span {g i} • ⊤ : Submodule R[X] N) := by
  rw [LinearMap.mem_ker, proj_of, Submodule.Quotient.mk_eq_zero]

/-- Every projection is surjective: a residue is the projection of the image of any element
representing it. -/
theorem proj_surjective (i : ι) : Function.Surjective (proj (g := g) (N := N) i) := fun y ↦ by
  obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨of g N n, proj_of i n⟩

end PolyFamilyLimitModule

end Ring

/-! ### The action of the polynomial-family limit -/

namespace PolyFamilyLimitModule

variable [CommRing R] {g : ι → R[X]} {N : Type*} [AddCommGroup N] [Module R[X] N]

/-- The polynomial-family limit `lim_i R[X]/(g i)` acts on `lim_i N/(g i)N` coordinatewise. -/
noncomputable instance : SMul (PolyFamilyLimit g) (PolyFamilyLimitModule g N) where
  smul a x := ⟨fun i ↦ PolyFamilyLimit.proj i a • proj i x,
    mem_polyFamilyModuleCompat.mpr fun i j h ↦ by
      rw [AdjoinRoot.factor_smul h, PolyFamilyLimit.algHomOfDvd_proj h, factor_proj h]⟩

/-- The coordinates of `a • x` are the products of the coordinates of `a` and `x`. -/
@[simp]
theorem proj_smul (i : ι) (a : PolyFamilyLimit g) (x : PolyFamilyLimitModule g N) :
    proj i (a • x) = PolyFamilyLimit.proj i a • proj i x :=
  (rfl)

noncomputable instance : Module (PolyFamilyLimit g) (PolyFamilyLimitModule g N) where
  one_smul x := ext fun i ↦ by rw [proj_smul, map_one, one_smul]
  mul_smul a b x := ext fun i ↦ by rw [proj_smul, proj_smul, proj_smul, map_mul, mul_smul]
  smul_zero a := ext fun i ↦ by simp only [proj_smul, map_zero, smul_zero]
  smul_add a x y := ext fun i ↦ by simp only [proj_smul, map_add, smul_add]
  add_smul a b x := ext fun i ↦ by simp only [proj_smul, map_add, add_smul]
  zero_smul x := ext fun i ↦ by simp only [proj_smul, map_zero, zero_smul]

/-- The action of the polynomial-family limit extends that of `R[X]`. -/
@[simp]
theorem fromPoly_smul (p : R[X]) (x : PolyFamilyLimitModule g N) :
    PolyFamilyLimit.fromPoly g p • x = p • x :=
  ext fun i ↦ by rw [proj_smul, PolyFamilyLimit.proj_fromPoly, AdjoinRoot.mk_smul, map_smul]

end PolyFamilyLimitModule

end TauCeti
