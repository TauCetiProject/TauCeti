/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.Module
public import TauCeti.RingTheory.Polynomial.FamilyLimit.Basic
import TauCeti.RingTheory.Ideal.Operations

/-!
# Inverse limits of module quotients along a family of polynomials

For a family of polynomials `g : ι → R[X]` over a ring `R` and an `R[X]`-module `N`, the
*polynomial-family limit* of `N` is the `R[X]`-module
`TauCeti.PolyFamilyLimitModule g N = lim_i N/(g i)N` of families `x i ∈ N/(g i)N` that are
compatible with every reduction map: whenever `g i ∣ g j`, reducing `x j` modulo `g i` gives
`x i`. The compatible-family construction, the projections, the universal property and the residue
map follow those of the polynomial-family limit of rings `TauCeti.PolyFamilyLimit g`, in
`TauCeti.RingTheory.Polynomial.FamilyLimit.Basic`.

When `R` is commutative, the limit ring `TauCeti.PolyFamilyLimit g = lim_i R[X]/(g i)` acts on
`lim_i N/(g i)N` coordinatewise: each `R[X]/(g i)` acts on `N/(g i)N`. This action extends that
of `R[X]` through `TauCeti.PolyFamilyLimit.fromPoly`. An `R[X]`-linear equivalence `e : R[X] ≃ N`
identifies the limit ring with `lim_i N/(g i)N`, sending `a` to `a • of g N (e 1)`.

For an `R`-module `M`, Mathlib's polynomial module `M[q] = PolynomialModule R M` and the family of
products of cyclotomic polynomials of orders in a set `S`, this is Habiro's completion `M[q]^S` of
the polynomial module, `TauCeti.CycloCompletionModule R S M`.

## Main definitions

* `TauCeti.polyFamilyModuleCompat g N`: the submodule of compatible families in `∏ i, N/(g i)N`.
* `TauCeti.PolyFamilyLimitModule g N`: the limit `lim_i N/(g i)N`.
* `TauCeti.PolyFamilyLimitModule.proj i`: the projection to `N/(g i)N`.
* `TauCeti.PolyFamilyLimitModule.liftCompatLinearMap`: the linear map induced by a compatible
  family of linear maps into the quotients.
* `TauCeti.PolyFamilyLimitModule.of g N`: the map `N → lim_i N/(g i)N` sending an element to its
  family of residues.
* For a commutative ring `R`, the `TauCeti.PolyFamilyLimit g`-module structure on
  `TauCeti.PolyFamilyLimitModule g N`, built from the action of `AdjoinRoot (g i) = R[X]/(g i)` on
  `N/(g i)N`.
* `TauCeti.PolyFamilyLimitModule.equivOfLinearEquiv e`: the identification of the limit ring with
  `lim_i N/(g i)N` induced by a linear equivalence `e : R[X] ≃ N`.
* `TauCeti.PolyFamilyLimitModule.projSemilinearMap i`: the projection to `N/(g i)N`, semilinear
  over the projection `TauCeti.PolyFamilyLimit.proj i` of the limit ring.

## Main results

* `TauCeti.PolyFamilyLimitModule.ext`: an element is determined by its projections.
* `TauCeti.PolyFamilyLimitModule.factor_proj`: the transition equation of the projections.
* `TauCeti.PolyFamilyLimitModule.proj_liftCompatLinearMap`,
  `TauCeti.PolyFamilyLimitModule.liftCompatLinearMap_unique`: the universal property of the
  inverse limit.
* `TauCeti.PolyFamilyLimitModule.proj_surjective`: every projection is surjective.
* `TauCeti.PolyFamilyLimitModule.proj_smul`: the polynomial-family limit acts coordinatewise.
* `TauCeti.PolyFamilyLimitModule.fromPoly_smul`: its action extends that of `R[X]`.
* `TauCeti.PolyFamilyLimitModule.equivOfLinearEquiv_fromPoly`,
  `TauCeti.PolyFamilyLimitModule.proj_equivOfLinearEquiv`: the identification induced by `e` sends
  the image of a polynomial `p` to the image of `e p`, and multiplies each coordinate by `e 1`.
* `TauCeti.PolyFamilyLimitModule.ker_proj_of_isSMulRegular`,
  `TauCeti.PolyFamilyLimitModule.proj_eq_zero_iff_of_isSMulRegular`: if `g i` acts injectively on
  `N` and every product `g i * g j` is a member of the family, the kernel of the projection to
  `N/(g i)N` is `g i` times the limit.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §7.3.
-/

public section

open Polynomial

namespace TauCeti

variable {R : Type*} {ι : Type*}

section Ring

variable [Ring R] (g : ι → R[X]) (N : Type*) [AddCommGroup N] [Module R[X] N]

/-- The compatible families in `∏ i, N/(g i)N`: those `x` for which, whenever `g i ∣ g j`, the
reduction from the quotient by `g j` to the quotient by `g i` sends `x j` to `x i`. -/
def polyFamilyModuleCompat :
    Submodule R[X] (∀ i, N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)) where
  carrier := {x | ∀ (i j : ι) (h : g i ∣ g j),
    Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd h ⊤) (x j) = x i}
  add_mem' hx hy i j h := by simp only [Pi.add_apply, map_add, hx i j h, hy i j h]
  zero_mem' i j h := by simp only [Pi.zero_apply, map_zero]
  smul_mem' c x hx i j h := by simp only [Pi.smul_apply, map_smul, hx i j h]

variable {g N} in
/-- A family of residues is compatible exactly when, for `g i ∣ g j`, reducing its coordinate at
`j` modulo `g i` gives its coordinate at `i`. -/
theorem mem_polyFamilyModuleCompat {x : ∀ i, N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)} :
    x ∈ polyFamilyModuleCompat g N ↔ ∀ (i j : ι) (h : g i ∣ g j),
      Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd h ⊤) (x j) = x i :=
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

/-- The projection to `N/(g i)N` takes the coordinate at `i` of the underlying family. -/
theorem proj_apply (i : ι) (x : PolyFamilyLimitModule g N) :
    proj i x = (x : ∀ i, N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)) i :=
  (rfl)

/-- The projection of a compatible family, viewed in the limit, is its coordinate. -/
@[simp]
theorem proj_mk (i : ι) (x : ∀ i, N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N))
    (hx : x ∈ polyFamilyModuleCompat g N) :
    proj i (⟨x, hx⟩ : PolyFamilyLimitModule g N) = x i :=
  (rfl)

/-- The transition equation: for `g i ∣ g j`, reducing the coordinate at `j` modulo `g i` gives
the coordinate at `i`. -/
@[simp]
theorem factor_proj {i j : ι} (hij : g i ∣ g j) (x : PolyFamilyLimitModule g N) :
    Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd hij ⊤) (proj j x) =
      proj i x := by
  rw [proj_apply, proj_apply]
  exact mem_polyFamilyModuleCompat.mp x.property i j hij

/-- An element of the limit is determined by its projections. -/
@[ext]
theorem ext {x y : PolyFamilyLimitModule g N} (hxy : ∀ i, proj i x = proj i y) : x = y :=
  Subtype.ext <| funext fun i ↦ by simpa only [proj_apply] using hxy i

section liftCompatLinearMap

variable {P : Type*} [AddCommMonoid P] [Module R[X] P]
  {φ : ∀ i, P →ₗ[R[X]] N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)}

/-- The universal property of the inverse limit: a family of linear maps `P → N/(g i)N`
compatible with the reductions induces a linear map into the limit. -/
noncomputable def liftCompatLinearMap
    (φ : ∀ i, P →ₗ[R[X]] N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N))
    (hφ : ∀ (i j : ι) (hij : g i ∣ g j),
      (Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd hij ⊤)).comp (φ j) =
        φ i) :
    P →ₗ[R[X]] PolyFamilyLimitModule g N :=
  (LinearMap.pi φ).codRestrict _ fun p ↦
    mem_polyFamilyModuleCompat.mpr fun i j hij ↦ by
      simpa using LinearMap.congr_fun (hφ i j hij) p

/-- The coordinate at `i` of the induced map is `φ i`. -/
@[simp]
theorem proj_liftCompatLinearMap (hφ) (i : ι) (p : P) :
    proj i (liftCompatLinearMap φ hφ p) = φ i p := by
  simp [proj_apply, liftCompatLinearMap]

/-- `proj_liftCompatLinearMap` as an equality of linear maps. -/
theorem proj_comp_liftCompatLinearMap (hφ) (i : ι) :
    (proj i).comp (liftCompatLinearMap φ hφ) = φ i :=
  LinearMap.ext (proj_liftCompatLinearMap hφ i)

/-- Two linear maps into the limit agree when all their projections agree. -/
theorem linearMap_ext {ψ₁ ψ₂ : P →ₗ[R[X]] PolyFamilyLimitModule g N}
    (hψ : ∀ i, (proj i).comp ψ₁ = (proj i).comp ψ₂) : ψ₁ = ψ₂ :=
  LinearMap.ext fun p ↦ ext fun i ↦ LinearMap.congr_fun (hψ i) p

/-- The induced map is the only linear map with the given projections. -/
theorem liftCompatLinearMap_unique (hφ) (ψ : P →ₗ[R[X]] PolyFamilyLimitModule g N)
    (hψ : ∀ i, (proj i).comp ψ = φ i) : ψ = liftCompatLinearMap φ hφ :=
  linearMap_ext fun i ↦ by rw [hψ, proj_comp_liftCompatLinearMap]

end liftCompatLinearMap

variable (g N) in
/-- The map `N → lim_i N/(g i)N` sending an element to its family of residues, induced by the
quotient maps `N → N/(g i)N`. -/
noncomputable def of : N →ₗ[R[X]] PolyFamilyLimitModule g N :=
  liftCompatLinearMap (fun i ↦ (Ideal.span {g i} • ⊤ : Submodule R[X] N).mkQ) fun _ _ hij ↦
    Submodule.factor_comp_mk (Submodule.ideal_span_singleton_smul_le_of_dvd hij ⊤)

/-- The projection to `N/(g i)N` of the image of `n` is the residue of `n`. -/
@[simp]
theorem proj_of (i : ι) (n : N) :
    proj i (of g N n) = Submodule.Quotient.mk (p := Ideal.span {g i} • ⊤) n := by
  simp [of]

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

/-- For a commutative ring `R`, the polynomial-family limit `lim_i R[X]/(g i)` acts on
`lim_i N/(g i)N` coordinatewise. -/
noncomputable instance : SMul (PolyFamilyLimit g) (PolyFamilyLimitModule g N) where
  smul a x := ⟨fun i ↦ PolyFamilyLimit.proj i a • proj i x,
    mem_polyFamilyModuleCompat.mpr fun i j h ↦ by
      simp only [AdjoinRoot.factor_smul h, PolyFamilyLimit.algHomOfDvd_proj, factor_proj h]⟩

/-- The coordinates of `a • x` are the products of the coordinates of `a` and `x`. -/
@[simp]
theorem proj_smul (i : ι) (a : PolyFamilyLimit g) (x : PolyFamilyLimitModule g N) :
    proj i (a • x) = PolyFamilyLimit.proj i a • proj i x :=
  (rfl)

noncomputable instance : Module (PolyFamilyLimit g) (PolyFamilyLimitModule g N) where
  one_smul x := ext fun i ↦ by simp only [proj_smul, map_one, one_smul]
  mul_smul a b x := ext fun i ↦ by simp only [proj_smul, map_mul, mul_smul]
  smul_zero a := ext fun i ↦ by simp only [proj_smul, map_zero, smul_zero]
  smul_add a x y := ext fun i ↦ by simp only [proj_smul, map_add, smul_add]
  add_smul a b x := ext fun i ↦ by simp only [proj_smul, map_add, add_smul]
  zero_smul x := ext fun i ↦ by simp only [proj_smul, map_zero, zero_smul]

/-- The projection to `N/(g i)N` as a semilinear map over the projection
`TauCeti.PolyFamilyLimit.proj i` of the limit ring. -/
noncomputable def projSemilinearMap (i : ι) :
    PolyFamilyLimitModule g N
      →ₛₗ[(PolyFamilyLimit.proj (g := g) i : PolyFamilyLimit g →+* AdjoinRoot (g i))]
      N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N) where
  toFun := proj i
  map_add' := map_add (proj i)
  map_smul' := proj_smul i

/-- The bundled projection is the `R[X]`-linear projection `TauCeti.PolyFamilyLimitModule.proj`. -/
@[simp]
theorem projSemilinearMap_apply (i : ι) (x : PolyFamilyLimitModule g N) :
    projSemilinearMap i x = proj i x :=
  (rfl)

/-- The action of the polynomial-family limit extends that of `R[X]`. -/
@[simp]
theorem fromPoly_smul (p : R[X]) (x : PolyFamilyLimitModule g N) :
    PolyFamilyLimit.fromPoly g p • x = p • x :=
  ext fun i ↦ by simp only [proj_smul, PolyFamilyLimit.proj_fromPoly, AdjoinRoot.mk_smul, map_smul]

/-! ### Kernels of the projections -/

section Kernel

variable {i : ι}

/-- **The kernel of a projection.** If `g i` acts injectively on `N` and every product
`g i * g j` is a member `g k` of the family, the kernel of the projection to `N/(g i)N` is `g i`
times the limit. -/
theorem ker_proj_of_isSMulRegular (hmul : ∀ j, ∃ k, g k = g i * g j)
    (hreg : IsSMulRegular N (g i)) :
    LinearMap.ker (proj i) =
      Ideal.span {g i} • (⊤ : Submodule R[X] (PolyFamilyLimitModule g N)) := by
  choose k hk using hmul
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.smul_le.2 fun r hr y _ ↦ ?_)
  · rw [LinearMap.mem_ker] at hx
    -- For each index `j`, the coordinate of `x` at `k j` is the class of some `g i • b j`.
    have hb (j : ι) : ∃ b : N, proj (k j) x = Submodule.Quotient.mk (g i • b) := by
      obtain ⟨p, hp⟩ := Submodule.Quotient.mk_surjective _ (proj (k j) x)
      have hp' : p ∈ Ideal.span {g i} • (⊤ : Submodule R[X] N) := by
        rw [← Submodule.Quotient.mk_eq_zero, ← hx,
          ← factor_proj (i := i) (j := k j) (by rw [hk]; exact dvd_mul_right _ _) x, ← hp,
          Submodule.mapQ_apply, LinearMap.id_apply]
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton_smul_top_iff.1 hp'
      exact ⟨b, hp.symm⟩
    choose b hb using hb
    -- The residues of the `b j` are compatible, as `g i` acts injectively on `N`.
    have hc : (fun j ↦ Submodule.Quotient.mk (p := Ideal.span {g j} • ⊤) (b j)) ∈
        polyFamilyModuleCompat g N := by
      refine mem_polyFamilyModuleCompat.2 fun j j' h ↦ ?_
      rw [Submodule.mapQ_apply, LinearMap.id_apply, Submodule.Quotient.eq]
      have hgb : g i • (b j' - b j) ∈ Ideal.span {g (k j)} • (⊤ : Submodule R[X] N) := by
        rw [smul_sub, ← Submodule.Quotient.eq, ← hb j,
          ← factor_proj (i := k j) (j := k j') (by rw [hk, hk]; exact mul_dvd_mul_left _ h) x,
          hb j', Submodule.mapQ_apply, LinearMap.id_apply]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton_smul_top_iff.1 hgb
      rw [hk, mul_smul] at hc
      exact Submodule.mem_span_singleton_smul_top_iff.2 ⟨c, hreg hc⟩
    refine Submodule.mem_span_singleton_smul_top_iff.2 ⟨⟨_, hc⟩, ext fun j ↦ ?_⟩
    rw [map_smul, proj_mk, ← Submodule.Quotient.mk_smul,
      ← factor_proj (i := j) (j := k j) (by rw [hk]; exact dvd_mul_left _ _) x, hb j,
      Submodule.mapQ_apply, LinearMap.id_apply]
  · obtain ⟨p, hp⟩ := Submodule.Quotient.mk_surjective _ (proj i y)
    rw [LinearMap.mem_ker, map_smul, ← hp, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hr Submodule.mem_top

/-- Under the hypotheses of `TauCeti.PolyFamilyLimitModule.ker_proj_of_isSMulRegular`, an element
of the limit projects to zero modulo `g i` exactly when it is `g i` times an element. -/
theorem proj_eq_zero_iff_of_isSMulRegular (hmul : ∀ j, ∃ k, g k = g i * g j)
    (hreg : IsSMulRegular N (g i)) (x : PolyFamilyLimitModule g N) :
    proj i x = 0 ↔ ∃ y, g i • y = x := by
  rw [← LinearMap.mem_ker, ker_proj_of_isSMulRegular hmul hreg,
    Submodule.mem_span_singleton_smul_top_iff]

end Kernel

end PolyFamilyLimitModule

/-! ### Rank-one free modules -/

namespace PolyFamilyLimitModule

variable [CommRing R] {g : ι → R[X]} {N : Type*} [AddCommGroup N] [Module R[X] N]

/-- For a linear equivalence `e : R[X] ≃ N`, every element of `N/(g i)N` is `c • e 1` for exactly
one residue `c` of `R[X]/(g i)`. -/
private theorem bijective_smul_mk (e : R[X] ≃ₗ[R[X]] N) (i : ι) :
    Function.Bijective fun c : AdjoinRoot (g i) ↦
      c • (Submodule.Quotient.mk (e 1) : N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)) := by
  refine ⟨fun c d hcd ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective c
    obtain ⟨p', rfl⟩ := AdjoinRoot.mk_surjective d
    simp only [AdjoinRoot.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      ← map_smul, smul_eq_mul, mul_one, ← map_sub, Submodule.mem_span_singleton_smul_top_iff] at hcd
    obtain ⟨y, hy⟩ := hcd
    rw [AdjoinRoot.mk_eq_mk]
    exact ⟨e.symm y, by rw [← smul_eq_mul, ← map_smul, hy, LinearEquiv.symm_apply_apply]⟩
  · obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨AdjoinRoot.mk (g i) (e.symm m), ?_⟩
    beta_reduce
    rw [AdjoinRoot.mk_smul, ← Submodule.Quotient.mk_smul, ← map_smul, smul_eq_mul, mul_one,
      LinearEquiv.apply_symm_apply]

/-- For a linear equivalence `e : R[X] ≃ N`, every element of `lim_i N/(g i)N` is
`a • of g N (e 1)` for exactly one element `a` of the limit ring. -/
private theorem bijective_smul_of (e : R[X] ≃ₗ[R[X]] N) :
    Function.Bijective fun a : PolyFamilyLimit g ↦ a • of g N (e 1) := by
  refine ⟨fun a b hab ↦ PolyFamilyLimit.ext fun i ↦ (bijective_smul_mk e i).1 ?_, fun x ↦ ?_⟩
  · simpa only [proj_smul, proj_of] using congrArg (proj i) hab
  -- The coordinates of the preimage are the residues `c i` with `c i • e 1 = proj i x`, which are
  -- compatible by uniqueness.
  choose c hc using fun i ↦ (bijective_smul_mk e i).2 (proj i x)
  refine ⟨⟨c, mem_polyFamilyCompat.2 fun i j h ↦ (bijective_smul_mk e i).1 ?_⟩, ext fun i ↦ ?_⟩
  · beta_reduce at hc ⊢
    rw [hc i, ← factor_proj h x, ← hc j, AdjoinRoot.factor_smul, Submodule.mapQ_apply,
      LinearMap.id_apply]
  · rw [proj_smul, PolyFamilyLimit.proj_mk, proj_of]
    exact hc i

/-- A linear equivalence `e : R[X] ≃ N` identifies the limit ring `lim_i R[X]/(g i)` with
`lim_i N/(g i)N`, linearly over the limit ring: `a` goes to `a • of g N (e 1)`. -/
noncomputable def equivOfLinearEquiv (e : R[X] ≃ₗ[R[X]] N) :
    PolyFamilyLimit g ≃ₗ[PolyFamilyLimit g] PolyFamilyLimitModule g N :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (of g N (e 1))) <| by
    simpa only [← LinearMap.toSpanSingleton_apply] using bijective_smul_of e

/-- The identification induced by `e` sends `a` to `a` times the image of `e 1`. -/
theorem equivOfLinearEquiv_apply (e : R[X] ≃ₗ[R[X]] N) (a : PolyFamilyLimit g) :
    equivOfLinearEquiv e a = a • of g N (e 1) := by
  rw [equivOfLinearEquiv, LinearEquiv.ofBijective_apply, LinearMap.toSpanSingleton_apply]

/-- The coordinate at `i` of the image of `a` is the coordinate of `a` times the residue of
`e 1`. -/
theorem proj_equivOfLinearEquiv (e : R[X] ≃ₗ[R[X]] N) (i : ι) (a : PolyFamilyLimit g) :
    proj i (equivOfLinearEquiv e a) =
      PolyFamilyLimit.proj i a • Submodule.Quotient.mk (p := Ideal.span {g i} • ⊤) (e 1) := by
  rw [equivOfLinearEquiv_apply, proj_smul, proj_of]

/-- The identification sends the image of a polynomial `p` in the limit ring to the image of
`e p`. -/
@[simp]
theorem equivOfLinearEquiv_fromPoly (e : R[X] ≃ₗ[R[X]] N) (p : R[X]) :
    equivOfLinearEquiv e (PolyFamilyLimit.fromPoly g p) = of g N (e p) := by
  rw [equivOfLinearEquiv_apply, fromPoly_smul, ← map_smul, ← map_smul, smul_eq_mul, mul_one]

/-- The inverse identification sends the image of `n` to the image of the polynomial
`e.symm n`. -/
@[simp]
theorem equivOfLinearEquiv_symm_of (e : R[X] ≃ₗ[R[X]] N) (n : N) :
    (equivOfLinearEquiv e).symm (of g N n) = PolyFamilyLimit.fromPoly g (e.symm n) := by
  rw [LinearEquiv.symm_apply_eq, equivOfLinearEquiv_fromPoly, LinearEquiv.apply_symm_apply]

end PolyFamilyLimitModule

end TauCeti
