/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Precomp
public import TauCeti.RingTheory.DedekindDomain.Different.Basic
public import TauCeti.RingTheory.DedekindDomain.Different.DualFamily
public import TauCeti.RingTheory.MatlisDuality.Basic

/-!
# Trace-dual quotient comparison for linear maps

For an integral domain `A` with fraction field `K`, a finite separable extension `L / K`, and the
integral closure `B` of `A` in `L` with `Bᵛ = Submodule.traceDual A K (1 : Submodule B L)`, the
trace descends to `traceDualQuotientMap : L ⧸ Bᵛ →ₗ[A] K ⧸ A`, yielding
`traceDualQuotientEquiv : L ⧸ Bᵛ ≃ₗ[B] MatlisDual A (K ⧸ A) B`,
`traceDualLinearMapEquiv : (M →ₗ[B] (L ⧸ Bᵛ)) ≃ₗ[A] (M →ₗ[A] (K ⧸ A))`, and its `B`-linear upgrade
`traceDualLinearMapPrecompEquiv :
  (M →ₗ[B] (L ⧸ Bᵛ)) ≃ₗ[B] PrecompModuleLinearMap A B M (K ⧸ A)`
when `B` is finite projective over `A`.

Without separability, when `A` is integrally closed,
`directTracePairing : L ⧸ B →ₗ[B] MatlisDual A (K ⧸ A) B` has kernel the image of the trace dual
`Bᵛ` in `L ⧸ B`. When moreover `L / K` is separable and `B` is a Dedekind domain (with `A`
integrally closed and `B` torsion-free over `A`), `directTracePairing` is injective iff
`differentIdeal A B = ⊤`; when in addition `differentIdeal A B` is principal, dividing by a
generator identifies `L ⧸ B ≃ₗ[B] L ⧸ Bᵛ`.

## References

* J.-P. Serre, *Local Fields*, Chapter III, §3.
* J. Neukirch, *Algebraic Number Theory*, Chapter III, §2.
-/

public section
noncomputable section

namespace TauCeti

section TraceDualQuotient

variable (A K B L : Type*) [CommRing A] [Field K] [CommRing B] [Field L]
  [Algebra A K] [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L]

/-- The `A`-linear map `L ⧸ Bᵛ → K ⧸ A` induced by `Algebra.trace K L`. -/
def traceDualQuotientMap :
    (L ⧸ Submodule.traceDual A K (1 : Submodule B L)) →ₗ[A] (K ⧸ (1 : Submodule A K)) :=
  ((Submodule.traceDual A K (1 : Submodule B L)).restrictScalars A).liftQ
    ((1 : Submodule A K).mkQ ∘ₗ (Algebra.trace K L).restrictScalars A) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_one]
      simpa [Algebra.traceForm_apply] using
        Submodule.mem_traceDual.mp hx 1 (Submodule.mem_one.mpr ⟨1, map_one _⟩)
@[simp] theorem traceDualQuotientMap_mk (x : L) :
    traceDualQuotientMap A K B L (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (Algebra.trace K L x) := (rfl)

/-- For `y ∈ Bᵛ`, multiplication by `y` descends to an `A`-linear map `K ⧸ A → L ⧸ Bᵛ`. -/
def mulByTraceDualQuotientMap (y : L) (hy : y ∈ Submodule.traceDual A K (1 : Submodule B L)) :
    (K ⧸ (1 : Submodule A K)) →ₗ[A] (L ⧸ Submodule.traceDual A K (1 : Submodule B L)) :=
  (1 : Submodule A K).liftQ
    { toFun := fun k ↦ Submodule.Quotient.mk (k • y)
      map_add' := fun _ _ ↦ by rw [add_smul, Submodule.Quotient.mk_add]
      map_smul' := fun _ _ ↦ by
        simp only [RingHom.id_apply, smul_assoc, Submodule.Quotient.mk_smul] } fun k hk ↦ by
      obtain ⟨a, rfl⟩ := Submodule.mem_one.mp hk
      rw [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, Submodule.Quotient.mk_eq_zero,
        algebraMap_smul, ← algebraMap_smul B a y]
      exact (Submodule.traceDual A K (1 : Submodule B L)).smul_mem (algebraMap A B a) hy
@[simp] theorem mulByTraceDualQuotientMap_mk (y : L)
    (hy : y ∈ Submodule.traceDual A K (1 : Submodule B L)) (k : K) :
    mulByTraceDualQuotientMap A K B L y hy (Submodule.Quotient.mk k) =
      Submodule.Quotient.mk (k • y) := (rfl)

/-- The `B`-linear trace-dual comparison map
`L ⧸ Bᵛ →ₗ[B] MatlisDual A (K ⧸ A) B`, obtained by coextending `traceDualQuotientMap`. -/
private def traceDualToMatlisDual :
    (L ⧸ Submodule.traceDual A K (1 : Submodule B L)) →ₗ[B]
      MatlisDual A (K ⧸ (1 : Submodule A K)) B :=
  MatlisDual.equivLinearMapDualRegular (R := A) (A := B)
    (N := L ⧸ Submodule.traceDual A K (1 : Submodule B L))
    ((MatlisDual.equivLinearMap A (K ⧸ (1 : Submodule A K)) _).symm
      (traceDualQuotientMap A K B L))

@[simp] private theorem traceDualToMatlisDual_apply
    (q : L ⧸ Submodule.traceDual A K (1 : Submodule B L)) (b : B) :
    MatlisDual.equivLinearMap A (K ⧸ (1 : Submodule A K)) B
      (traceDualToMatlisDual A K B L q) b = traceDualQuotientMap A K B L (b • q) := by
  simp [traceDualToMatlisDual]

end TraceDualQuotient

section TraceDualEquiv

variable (A K B L : Type*) [CommRing A] [Field K] [CommRing B] [Field L]
  [Algebra A K] [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L]
  [IsDomain A] [IsFractionRing A K] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [IsIntegralClosure B A L]

omit [IsDomain A] [IsFractionRing A K] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [IsIntegralClosure B A L] in
/-- Action of `c : B` on `mulByTraceDualQuotientMap y hy q` under `traceDualQuotientMap`. -/
private theorem traceDualQuotientMap_smul_mulByTraceDualQuotientMap
    (y : L) (hy : y ∈ Submodule.traceDual A K (1 : Submodule B L)) (c : B)
    (a : A) (ha : algebraMap A K a = Algebra.trace K L (y * algebraMap B L c))
    (q : K ⧸ (1 : Submodule A K)) :
    traceDualQuotientMap A K B L (c • mulByTraceDualQuotientMap A K B L y hy q) = a • q := by
  obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [mulByTraceDualQuotientMap_mk, ← Submodule.Quotient.mk_smul, traceDualQuotientMap_mk,
    ← Submodule.Quotient.mk_smul]
  congr 1
  calc Algebra.trace K L (c • (k • y))
    = Algebra.trace K L (k • (y * algebraMap B L c)) := by
        rw [smul_comm, Algebra.smul_def c y, mul_comm _ y]
  _ = k * Algebra.trace K L (y * algebraMap B L c) := by rw [map_smul, smul_eq_mul]
  _ = a • k := by rw [← ha, mul_comm, ← Algebra.smul_def]

omit [IsDomain A] [IsFractionRing A K] in
/-- `traceDualToMatlisDual` is invertible via any finite trace-dual family `(b, y)`. -/
private theorem traceDualToMatlisDual_sum_mulBy {n : ℕ} (b : Fin n → B) (y : Fin n → L)
    (hy : ∀ i, y i ∈ Submodule.traceDual A K (1 : Submodule B L))
    (hsum : ∀ x : L, ∑ i, Algebra.trace K L (x * algebraMap B L (b i)) • y i = x)
    (f : MatlisDual A (K ⧸ (1 : Submodule A K)) B) :
    traceDualToMatlisDual A K B L
        (∑ i, mulByTraceDualQuotientMap A K B L (y i) (hy i)
          (MatlisDual.equivLinearMap A (K ⧸ (1 : Submodule A K)) B f (b i))) = f := by
  apply MatlisDual.ext
  intro c
  have hmem (i : Fin n) :
      ∃ a : A, algebraMap A K a = Algebra.trace K L (y i * algebraMap B L c) := by
    simpa [Algebra.traceForm_apply, mul_comm (y i)] using
      Submodule.mem_traceDual.mp (hy i) (algebraMap B L c) (Submodule.mem_one.mpr ⟨c, rfl⟩)
  choose a ha using hmem
  have ha_sum : ∑ i, a i • b i = c := sum_smul_eq_of_dualFamily A K b y hsum c a ha
  calc MatlisDual.equivLinearMap A (K ⧸ (1 : Submodule A K)) B
        (traceDualToMatlisDual A K B L
          (∑ i, mulByTraceDualQuotientMap A K B L (y i) (hy i)
            (MatlisDual.equivLinearMap A (K ⧸ (1 : Submodule A K)) B f (b i)))) c
    = ∑ i, traceDualQuotientMap A K B L
        (c • mulByTraceDualQuotientMap A K B L (y i) (hy i)
          (MatlisDual.equivLinearMap A (K ⧸ (1 : Submodule A K)) B f (b i))) := by
        rw [traceDualToMatlisDual_apply, Finset.smul_sum, map_sum]
  _ = ∑ i, a i • MatlisDual.equivLinearMap A (K ⧸ (1 : Submodule A K)) B f (b i) :=
        Finset.sum_congr rfl fun i _ ↦
          traceDualQuotientMap_smul_mulByTraceDualQuotientMap A K B L
            (y i) (hy i) c (a i) (ha i) _
  _ = MatlisDual.equivLinearMap A (K ⧸ (1 : Submodule A K)) B f (∑ i, a i • b i) := by
        simp only [map_sum, map_smul]
  _ = MatlisDual.equivLinearMap A (K ⧸ (1 : Submodule A K)) B f c := by rw [ha_sum]

section FiniteProjective

variable [Module.Finite A B] [Module.Projective A B]

/-- Canonical `B`-linear equivalence `L ⧸ Bᵛ ≃ₗ[B] MatlisDual A (K ⧸ A) B`. -/
def traceDualQuotientEquiv :
    (L ⧸ Submodule.traceDual A K (1 : Submodule B L)) ≃ₗ[B]
      MatlisDual A (K ⧸ (1 : Submodule A K)) B :=
  LinearEquiv.ofBijective (traceDualToMatlisDual A K B L) <| by
    obtain ⟨n, b, y, hy, hsum⟩ := exists_sum_trace_mul_smul_eq A K (B := B) (L := L)
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun f ↦ ∑ i, mulByTraceDualQuotientMap A K B L (y i) (hy i)
          (MatlisDual.equivLinearMap A (K ⧸ (1 : Submodule A K)) B f (b i)),
        fun q ↦ ?_, traceDualToMatlisDual_sum_mulBy A K B L b y hy hsum⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hbi (i : Fin n) :
        traceDualQuotientMap A K B L (b i • Submodule.Quotient.mk x) =
          Submodule.Quotient.mk (Algebra.trace K L (x * algebraMap B L (b i))) := by
      rw [← Submodule.Quotient.mk_smul, traceDualQuotientMap_mk, Algebra.smul_def, mul_comm]
    simp only [traceDualToMatlisDual_apply, hbi, mulByTraceDualQuotientMap_mk]
    simp_rw [← Submodule.mkQ_apply]
    rw [← map_sum, hsum x]

@[simp] theorem traceDualQuotientEquiv_apply
    (q : L ⧸ Submodule.traceDual A K (1 : Submodule B L)) (b : B) :
    MatlisDual.equivLinearMap A (K ⧸ (1 : Submodule A K)) B
      (traceDualQuotientEquiv A K B L q) b = traceDualQuotientMap A K B L (b • q) :=
  traceDualToMatlisDual_apply A K B L q b

/-- Explicit formula for `(traceDualQuotientEquiv).symm` via any finite trace-dual family. -/
theorem traceDualQuotientEquiv_symm_apply_of_dualFamily {n : ℕ} (b : Fin n → B) (y : Fin n → L)
    (hy : ∀ i, y i ∈ Submodule.traceDual A K (1 : Submodule B L))
    (hsum : ∀ x : L, ∑ i, Algebra.trace K L (x * algebraMap B L (b i)) • y i = x)
    (f : MatlisDual A (K ⧸ (1 : Submodule A K)) B) :
    (traceDualQuotientEquiv A K B L).symm f =
      ∑ i, mulByTraceDualQuotientMap A K B L (y i) (hy i)
        (MatlisDual.equivLinearMap A (K ⧸ (1 : Submodule A K)) B f (b i)) :=
  (traceDualQuotientEquiv A K B L).symm_apply_eq.mpr
    (traceDualToMatlisDual_sum_mulBy A K B L b y hy hsum f).symm

/-- **Inverse-different trace comparison for linear maps**: when `B` is finite projective over `A`,
postcomposition with `traceDualQuotientMap` gives `(M →ₗ[B] (L ⧸ Bᵛ)) ≃ₗ[A] (M →ₗ[A] (K ⧸ A))`. -/
def traceDualLinearMapEquiv (M : Type*) [AddCommGroup M] [Module B M] [Module A M]
    [IsScalarTower A B M] :
    (M →ₗ[B] (L ⧸ Submodule.traceDual A K (1 : Submodule B L))) ≃ₗ[A]
      (M →ₗ[A] (K ⧸ (1 : Submodule A K))) :=
  letI : SMulCommClass B A (L ⧸ Submodule.traceDual A K (1 : Submodule B L)) :=
    ⟨fun b a q ↦ by rw [← algebraMap_smul B a, ← mul_smul, mul_comm b, mul_smul, algebraMap_smul]⟩
  let e := traceDualQuotientEquiv A K B L
  let congrR :
      (M →ₗ[B] (L ⧸ Submodule.traceDual A K (1 : Submodule B L))) ≃ₗ[A]
        (M →ₗ[B] MatlisDual A (K ⧸ (1 : Submodule A K)) B) :=
    LinearEquiv.ofLinearMap
      (LinearMap.compRight A e.toLinearMap) (LinearMap.compRight A e.symm.toLinearMap)
      (LinearMap.ext fun φ ↦ LinearMap.ext fun m ↦ e.apply_symm_apply (φ m))
      (LinearMap.ext fun φ ↦ LinearMap.ext fun m ↦ e.symm_apply_apply (φ m))
  congrR.trans ((MatlisDual.equivLinearMapDualRegular (R := A) (A := B) (N := M)).symm.trans
    (MatlisDual.equivLinearMap A _ M))

@[simp] theorem traceDualLinearMapEquiv_apply {M : Type*} [AddCommGroup M] [Module B M]
    [Module A M] [IsScalarTower A B M]
    (φ : M →ₗ[B] (L ⧸ Submodule.traceDual A K (1 : Submodule B L))) (m : M) :
    traceDualLinearMapEquiv A K B L M φ m = traceDualQuotientMap A K B L (φ m) := by
  simp [traceDualLinearMapEquiv, traceDualQuotientEquiv, LinearMap.compRight_apply, one_smul]

/-- `traceDualLinearMapEquiv` is compatible with the `B`-module structure on `M`. -/
theorem traceDualLinearMapEquiv_smul_apply {M : Type*} [AddCommGroup M] [Module B M] [Module A M]
    [IsScalarTower A B M] (b : B)
    (φ : M →ₗ[B] (L ⧸ Submodule.traceDual A K (1 : Submodule B L))) (m : M) :
    traceDualLinearMapEquiv A K B L M (b • φ) m = traceDualLinearMapEquiv A K B L M φ (b • m) := by
  simp [traceDualLinearMapEquiv_apply, map_smul]

/-- Naturality of `traceDualLinearMapEquiv` under precomposition by `B`-linear maps. -/
theorem traceDualLinearMapEquiv_comp {M M' : Type*} [AddCommGroup M] [Module B M] [Module A M]
    [IsScalarTower A B M] [AddCommGroup M'] [Module B M'] [Module A M'] [IsScalarTower A B M']
    (f : M' →ₗ[B] M) (φ : M →ₗ[B] (L ⧸ Submodule.traceDual A K (1 : Submodule B L))) :
    traceDualLinearMapEquiv A K B L M' (φ ∘ₗ f) =
      (traceDualLinearMapEquiv A K B L M φ) ∘ₗ f.restrictScalars A :=
  LinearMap.ext fun _ ↦ by simp

/-- Bundled naturality of `traceDualLinearMapEquiv` under precomposition by `B`-linear maps. -/
theorem traceDualLinearMapEquiv_comp_lcomp {M M' : Type*} [AddCommGroup M] [Module B M]
    [Module A M] [IsScalarTower A B M] [AddCommGroup M'] [Module B M'] [Module A M']
    [IsScalarTower A B M'] (f : M' →ₗ[B] M) :
    (traceDualLinearMapEquiv A K B L M').toLinearMap ∘ₗ
        (LinearMap.lcomp B (L ⧸ Submodule.traceDual A K (1 : Submodule B L)) f).restrictScalars A =
      LinearMap.lcomp A (K ⧸ (1 : Submodule A K)) (f.restrictScalars A) ∘ₗ
        (traceDualLinearMapEquiv A K B L M).toLinearMap :=
  LinearMap.ext fun φ ↦ traceDualLinearMapEquiv_comp A K B L f φ

/-- Explicit formula for `(traceDualLinearMapEquiv).symm` via any finite trace-dual family. -/
theorem traceDualLinearMapEquiv_symm_apply_of_dualFamily {M : Type*} [AddCommGroup M] [Module B M]
    [Module A M] [IsScalarTower A B M] {n : ℕ} (b : Fin n → B) (y : Fin n → L)
    (hy : ∀ i, y i ∈ Submodule.traceDual A K (1 : Submodule B L))
    (hsum : ∀ x : L, ∑ i, Algebra.trace K L (x * algebraMap B L (b i)) • y i = x)
    (ψ : M →ₗ[A] (K ⧸ (1 : Submodule A K))) (m : M) :
    (traceDualLinearMapEquiv A K B L M).symm ψ m =
      ∑ i, mulByTraceDualQuotientMap A K B L (y i) (hy i) (ψ (b i • m)) := by
  let f : MatlisDual A (K ⧸ (1 : Submodule A K)) B :=
    MatlisDual.equivLinearMapDualRegular (R := A) (A := B) (N := M)
      ((MatlisDual.equivLinearMap A _ M).symm ψ) m
  have hf_apply (i : Fin n) :
      MatlisDual.equivLinearMap A (K ⧸ (1 : Submodule A K)) B f (b i) = ψ (b i • m) :=
    (MatlisDual.equivLinearMapDualRegular_apply_apply _ m (b i)).trans (by simp)
  have hsymm := traceDualQuotientEquiv_symm_apply_of_dualFamily A K B L b y hy hsum f
  simpa [traceDualLinearMapEquiv, LinearMap.compRight_apply, f, hf_apply] using hsymm

/-- **`B`-linear inverse-different trace comparison**: upgrading `traceDualLinearMapEquiv` to a
`B`-linear equivalence into `PrecompModuleLinearMap A B M (K ⧸ A)`. -/
def traceDualLinearMapPrecompEquiv (M : Type*) [AddCommGroup M] [Module B M] [Module A M]
    [IsScalarTower A B M] :
    (M →ₗ[B] (L ⧸ Submodule.traceDual A K (1 : Submodule B L))) ≃ₗ[B]
      TauCeti.Algebra.PrecompModuleLinearMap A B M (K ⧸ (1 : Submodule A K)) where
  toFun φ := (TauCeti.Algebra.PrecompModuleLinearMap.equivLinearMap A B M _).symm
    (traceDualLinearMapEquiv A K B L M φ)
  invFun ψ := (traceDualLinearMapEquiv A K B L M).symm
    (TauCeti.Algebra.PrecompModuleLinearMap.equivLinearMap A B M _ ψ)
  left_inv φ := by simp
  right_inv ψ := (TauCeti.Algebra.PrecompModuleLinearMap.equivLinearMap A B M _).injective
    (by simp)
  map_add' φ₁ φ₂ := (TauCeti.Algebra.PrecompModuleLinearMap.equivLinearMap A B M _).injective
    (by simp)
  map_smul' b φ := (TauCeti.Algebra.PrecompModuleLinearMap.equivLinearMap A B M _).injective <|
    LinearMap.ext fun m ↦ by simp

@[simp] theorem equivLinearMap_traceDualLinearMapPrecompEquiv {M : Type*} [AddCommGroup M]
    [Module B M] [Module A M] [IsScalarTower A B M]
    (φ : M →ₗ[B] (L ⧸ Submodule.traceDual A K (1 : Submodule B L))) :
    TauCeti.Algebra.PrecompModuleLinearMap.equivLinearMap A B M _
        (traceDualLinearMapPrecompEquiv A K B L M φ) =
      traceDualLinearMapEquiv A K B L M φ := by
  simp [traceDualLinearMapPrecompEquiv]

@[simp] theorem traceDualLinearMapPrecompEquiv_apply {M : Type*} [AddCommGroup M]
    [Module B M] [Module A M] [IsScalarTower A B M]
    (φ : M →ₗ[B] (L ⧸ Submodule.traceDual A K (1 : Submodule B L))) (m : M) :
    traceDualLinearMapPrecompEquiv A K B L M φ m = traceDualQuotientMap A K B L (φ m) := by
  rw [← TauCeti.Algebra.PrecompModuleLinearMap.equivLinearMap_apply (R := A) (B := B)
      (traceDualLinearMapPrecompEquiv A K B L M φ) m,
    equivLinearMap_traceDualLinearMapPrecompEquiv, traceDualLinearMapEquiv_apply]

/-- Explicit formula for `(traceDualLinearMapPrecompEquiv).symm` via any finite trace-dual
family. -/
theorem traceDualLinearMapPrecompEquiv_symm_apply_of_dualFamily {M : Type*} [AddCommGroup M]
    [Module B M] [Module A M] [IsScalarTower A B M] {n : ℕ} (b : Fin n → B) (y : Fin n → L)
    (hy : ∀ i, y i ∈ Submodule.traceDual A K (1 : Submodule B L))
    (hsum : ∀ x : L, ∑ i, Algebra.trace K L (x * algebraMap B L (b i)) • y i = x)
    (ψ : TauCeti.Algebra.PrecompModuleLinearMap A B M (K ⧸ (1 : Submodule A K))) (m : M) :
    (traceDualLinearMapPrecompEquiv A K B L M).symm ψ m =
      ∑ i, mulByTraceDualQuotientMap A K B L (y i) (hy i) (ψ (b i • m)) := by
  simpa [traceDualLinearMapPrecompEquiv] using
    traceDualLinearMapEquiv_symm_apply_of_dualFamily A K B L b y hy hsum
      (TauCeti.Algebra.PrecompModuleLinearMap.equivLinearMap A B M _ ψ) m

end FiniteProjective

end TraceDualEquiv

section PrincipalDifferent

variable (A K B L : Type*) [CommRing A] [Field K] [CommRing B] [Field L]
  [Algebra A K] [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L]
  [IsDomain A] [IsFractionRing A K] [IsFractionRing B L]
  [IsIntegrallyClosed A] [IsIntegralClosure B A L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsDedekindDomain B]
  [Module.IsTorsionFree A B]

/-- With `A` integrally closed and `B` a Dedekind domain, when
`differentIdeal A B = Ideal.span {δ}`, dividing by `δ` induces a `B`-linear equivalence
`(L ⧸ B) ≃ₗ[B] (L ⧸ Bᵛ)`. -/
def quotientEquivTraceDualQuotientOfDifferentIdealEqSpan {δ : B}
    (hδ : differentIdeal A B = Ideal.span {δ}) :
    (L ⧸ (1 : Submodule B L)) ≃ₗ[B] (L ⧸ Submodule.traceDual A K (1 : Submodule B L)) :=
  let u : Lˣ := Units.mk0 (algebraMap B L δ)
    (algebraMap_ne_zero_of_differentIdeal_eq_span (R := A) (K := K) (L := L) hδ)
  Submodule.Quotient.equiv _ _ (u.mulRightLinearEquiv B).symm <| by
    ext y
    rw [Submodule.mem_map_equiv, mem_traceDual_one_iff_mul_of_differentIdeal_eq_span hδ]
    simp [u]
@[simp] theorem quotientEquivTraceDualQuotientOfDifferentIdealEqSpan_mk {δ : B}
    (hδ : differentIdeal A B = Ideal.span {δ}) (x : L) :
    quotientEquivTraceDualQuotientOfDifferentIdealEqSpan A K B L hδ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (x / algebraMap B L δ) := by
  simp [quotientEquivTraceDualQuotientOfDifferentIdealEqSpan, div_eq_mul_inv]
@[simp] theorem quotientEquivTraceDualQuotientOfDifferentIdealEqSpan_symm_mk {δ : B}
    (hδ : differentIdeal A B = Ideal.span {δ}) (x : L) :
    (quotientEquivTraceDualQuotientOfDifferentIdealEqSpan A K B L hδ).symm
        (Submodule.Quotient.mk x) = Submodule.Quotient.mk (x * algebraMap B L δ) := (rfl)

end PrincipalDifferent

section DirectTrace

variable (A K B L : Type*) [CommRing A] [Field K] [CommRing B] [Field L]
  [Algebra A K] [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L]
  [IsFractionRing A K] [IsIntegrallyClosed A] [IsIntegralClosure B A L] [FiniteDimensional K L]

/-- The direct `A`-linear trace map `L ⧸ B → K ⧸ A`, descending from `Algebra.trace K L`. -/
def directTraceQuotientMap : (L ⧸ (1 : Submodule B L)) →ₗ[A] (K ⧸ (1 : Submodule A K)) :=
  (traceDualQuotientMap A K B L).comp
    ((Submodule.factor Submodule.one_le_traceDual_one).restrictScalars A)
@[simp] theorem directTraceQuotientMap_mk (x : L) :
    directTraceQuotientMap A K B L (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (Algebra.trace K L x) := (rfl)

/-- The `B`-linear direct trace pairing `L ⧸ B →ₗ[B] MatlisDual A (K ⧸ A) B` sending `[x]` to
`b ↦ [Tr_{L/K}(b x)]`, obtained by factoring through `traceDualToMatlisDual`. -/
def directTracePairing :
    (L ⧸ (1 : Submodule B L)) →ₗ[B] MatlisDual A (K ⧸ (1 : Submodule A K)) B :=
  (traceDualToMatlisDual A K B L).comp (Submodule.factor Submodule.one_le_traceDual_one)

@[simp] theorem directTracePairing_mk_apply (x : L) (b : B) :
    MatlisDual.equivLinearMap A (K ⧸ (1 : Submodule A K)) B
        (directTracePairing A K B L (Submodule.Quotient.mk x)) b =
      Submodule.Quotient.mk (Algebra.trace K L (algebraMap B L b * x)) := by
  simp only [directTracePairing, LinearMap.comp_apply, traceDualToMatlisDual_apply, ← map_smul,
    ← Submodule.Quotient.mk_smul]
  rw [← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply,
    traceDualQuotientMap_mk, Algebra.smul_def]

/-- When `L / K` is separable and `B` is finite projective over `A`, `directTracePairing` factors
through the canonical `B`-linear equivalence `traceDualQuotientEquiv`. -/
theorem directTracePairing_eq_traceDualQuotientEquiv_comp_factor [IsDomain A]
    [Algebra.IsSeparable K L] [Module.Finite A B] [Module.Projective A B] :
    directTracePairing A K B L =
      (traceDualQuotientEquiv A K B L).toLinearMap.comp
        (Submodule.factor Submodule.one_le_traceDual_one) :=
  LinearMap.ext fun q ↦ MatlisDual.ext fun b ↦ by
    simp [directTracePairing, traceDualQuotientEquiv_apply]

/-- When `L / K` is separable and `B` is finite projective over `A`, pointwise factorization of
`directTracePairing` through `traceDualQuotientEquiv`. -/
theorem directTracePairing_apply [IsDomain A] [Algebra.IsSeparable K L]
    [Module.Finite A B] [Module.Projective A B] (q : L ⧸ (1 : Submodule B L)) :
    directTracePairing A K B L q =
      traceDualQuotientEquiv A K B L (Submodule.factor Submodule.one_le_traceDual_one q) :=
  LinearMap.congr_fun (directTracePairing_eq_traceDualQuotientEquiv_comp_factor A K B L) q

/-- An element `[x] ∈ L ⧸ B` lies in the kernel of `directTracePairing` if and only if `x ∈ Bᵛ`. -/
theorem mem_ker_directTracePairing_iff (x : L) :
    Submodule.Quotient.mk (p := (1 : Submodule B L)) x ∈
        LinearMap.ker (directTracePairing A K B L) ↔
      x ∈ Submodule.traceDual A K (1 : Submodule B L) := by
  rw [LinearMap.mem_ker, MatlisDual.ext_iff, Submodule.mem_traceDual]
  refine ⟨fun h y hy ↦ ?_, fun h b ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := Submodule.mem_one.mp hy
    simpa [Algebra.traceForm_apply, mul_comm, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_one] using h b
  · simpa [Algebra.traceForm_apply, mul_comm, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_one] using h (algebraMap B L b) (Submodule.mem_one.mpr ⟨b, rfl⟩)

/-- **Kernel of the naive trace pairing**: `ker(L ⧸ B →ₗ[B] MatlisDual A (K ⧸ A) B)` is
precisely the image of the trace dual `Bᵛ` in `L ⧸ B`. -/
theorem ker_directTracePairing :
    LinearMap.ker (directTracePairing A K B L) =
      (Submodule.traceDual A K (1 : Submodule B L)).map (1 : Submodule B L).mkQ := by
  ext q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [mem_ker_directTracePairing_iff, Submodule.mem_map]
  refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
  have hxy : y - x ∈ (1 : Submodule B L) :=
    (Submodule.Quotient.eq (1 : Submodule B L)).mp hyx
  simpa using (Submodule.traceDual A K (1 : Submodule B L)).sub_mem hy
    (Submodule.one_le_traceDual_one hxy)

/-- The direct trace pairing `L ⧸ B →ₗ[B] MatlisDual A (K ⧸ A) B` is injective iff `Bᵛ = B`. -/
theorem ker_directTracePairing_eq_bot_iff :
    LinearMap.ker (directTracePairing A K B L) = ⊥ ↔
      Submodule.traceDual A K (1 : Submodule B L) = 1 := by
  rw [ker_directTracePairing, eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot,
    Submodule.ker_mkQ]
  exact ⟨fun h ↦ le_antisymm h Submodule.one_le_traceDual_one, fun h x hx ↦ h ▸ hx⟩

/-- When `L / K` is separable and `B` is a Dedekind domain (with `A` an integrally closed domain
and `B` torsion-free over `A`), `directTracePairing` is injective iff `differentIdeal A B = ⊤`. -/
theorem ker_directTracePairing_eq_bot_iff_differentIdeal_eq_top
    [IsDomain A] [Algebra.IsSeparable K L] [IsDedekindDomain B] [Module.IsTorsionFree A B] :
    LinearMap.ker (directTracePairing A K B L) = ⊥ ↔ differentIdeal A B = ⊤ := by
  rw [ker_directTracePairing_eq_bot_iff]
  refine ⟨fun h ↦ eq_top_iff.mpr fun y _ ↦ ?_,
    fun h ↦ le_antisymm (fun x hx ↦ ?_) Submodule.one_le_traceDual_one⟩
  · rw [mem_differentIdeal_iff_forall_mem_traceDual (R := A) (K := K) (L := L), h]
    rintro _ hx; obtain ⟨b, rfl⟩ := Submodule.mem_one.mp hx
    exact Submodule.mem_one.mpr ⟨b * y, map_mul (algebraMap B L) b y⟩
  · simpa using (mem_traceDual_one_iff_forall_mem_differentIdeal (R := A) (K := K)).mp hx
      1 (h.symm ▸ Submodule.mem_top)

end DirectTrace

end TauCeti
