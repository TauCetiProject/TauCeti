/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.LinearAlgebra.End.Exp
public import TauCeti.LinearAlgebra.End.TensorProduct
public import TauCeti.RingTheory.Isocrystal.PhiNAlgebra.Eigenspace
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Removing the monodromy with `exp(u N)`

Let `S` be a `(φ, N)`-algebra over `(L, σ, c)` which is also a `ℚ`-algebra, with an element `u` such
that `N u = -1` and `φ u = c u`, such as the logarithm `u` in `B_st = B_cris[u]`, for `c = p`. Let
`M` be an `L`-module with a semilinear Frobenius `φ_M` and a locally nilpotent monodromy `N_M`, with
`N_M φ_M = c φ_M N_M`. The `S`-linear automorphism

`exp(u N_M) : S ⊗[L] M → S ⊗[L] M`, `s ⊗ m ↦ ∑ᵢ (uⁱ s / i!) ⊗ N_Mⁱ m`,

carries the operators `φ_S ⊗ φ_M` and `N_S ⊗ 1` to the diagonal operators `φ_S ⊗ φ_M` and
`N_S ⊗ 1 + 1 ⊗ N_M`. So it identifies the horizontal Frobenius eigenspaces of `S ⊗[L] M` with
those for the zero monodromy on `M`, linearly over `S^{N = 0, φ = 1}`. For `S = B_st` this ring is
`B_e`, so the bundle on the punctured Fargues–Fontaine curve attached to `M` depends, up to
isomorphism, only on the underlying isocrystal.

If moreover `M` is flat over `L`, as over a field, and the kernel of `N_S` is an `L`-algebra `S₀`
with Frobenius `φ₀`, as `B_st^{N = 0} = B_cris`, then `y ↦ exp(u N_M) y` is an isomorphism of
`E`-modules from `(S₀ ⊗[L] M)^{φ = a}` to the horizontal eigenspace `(S ⊗[L] M)^{N = 0, φ = a}`. For
periods it is `(B_cris ⊗ M)^{φ = 1} ≃ (B_st ⊗ M)^{N = 0, φ = 1}`.

## Main definitions

* `TauCeti.PhiNAlgebra.horizontalLift u hN`: the automorphism `exp(u N)` of `S ⊗[L] M`, for a
  locally nilpotent `N`.
* `TauCeti.PhiNAlgebra.horizontalEigenspaceEquiv`: `exp(u N)` as an isomorphism from the
  horizontal eigenspace of `(φ_M, 0)` to that of `(φ_M, N_M)`.
* `TauCeti.PhiNAlgebra.horizontalEigenspaceEquivOfKer`: the isomorphism from
  `(S₀ ⊗[L] M)^{φ = a}` to `(S ⊗[L] M)^{N = 0, φ = a}`, where `S₀` is the kernel of `N_S`.
* `TauCeti.PhiNAlgebra.adjoinLogEigenspaceEquiv`: the case `S = S₀[X]`.

## Main results

* `TauCeti.PhiNAlgebra.tensorMonodromy_horizontalLift`,
  `TauCeti.PhiNAlgebra.tensorFrobenius_horizontalLift`: the action of the operators on `exp(u N) x`.
* `TauCeti.PhiNAlgebra.horizontalLift_mem_horizontalEigenspace_iff`: `exp(u N)` identifies the
  horizontal eigenspaces.
* `TauCeti.PhiNAlgebra.horizontalLift_symm`: the inverse of `exp(u N)` is `exp(-u N)`.
* `AlgHom.rTensor_horizontalLift`: `exp(u N)` is natural in `(S, u)`.
* `LinearMap.baseChange_horizontalLift`: `exp(u N)` is natural in `(M, N)`.

## References

* P. Colmez and W. Nizioł, *On the cohomology of p-adic analytic spaces, II: The
  `C_st`-conjecture*, Duke Math. J. 174 (2025), Lemma 5.17 and its proof.
* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994).
-/

public section

open Module Module.End TensorProduct

namespace TauCeti

namespace PhiNAlgebra

variable {L : Type*} [CommRing L]

section Lift

variable {S S' : Type*} [CommRing S] [Algebra L S] [Algebra ℚ S] [CommRing S'] [Algebra L S']
  [Algebra ℚ S'] {M : Type*} [AddCommGroup M] [Module L M] {N : Module.End L M}

/-- **The horizontal lift** `exp(u N)`: the `S`-linear automorphism
`s ⊗ m ↦ ∑ᵢ (uⁱ s / i!) ⊗ Nⁱ m` of `S ⊗[L] M`, for a `ℚ`-algebra `S`, an element `u ∈ S` and a
locally nilpotent endomorphism `N` of `M`. -/
noncomputable def horizontalLift (u : S) (hN : ∀ m, ∃ n, (N ^ n) m = 0) :
    S ⊗[L] M ≃ₗ[S] S ⊗[L] M :=
  locallyNilpotentExp (u • N.baseChange S)
    (exists_pow_smul_apply_eq_zero (exists_pow_baseChange_apply_eq_zero hN) u)

/-- The horizontal lift is the exponential of the locally nilpotent endomorphism `u N`. -/
theorem horizontalLift_def (u : S) (hN : ∀ m, ∃ n, (N ^ n) m = 0) :
    horizontalLift u hN = locallyNilpotentExp (u • N.baseChange S)
      (exists_pow_smul_apply_eq_zero (exists_pow_baseChange_apply_eq_zero hN) u) := (rfl)

/-- The inverse of the horizontal lift `exp(u N)` is `exp(-u N)`. -/
@[simp]
theorem horizontalLift_symm (u : S) (hN : ∀ m, ∃ n, (N ^ n) m = 0) :
    (horizontalLift u hN : S ⊗[L] M ≃ₗ[S] S ⊗[L] M).symm = horizontalLift (-u) hN := by
  rw [horizontalLift_def, horizontalLift_def, locallyNilpotentExp_symm]
  exact locallyNilpotentExp_congr _ _ _ (neg_smul u (N.baseChange S)).symm

/-- The horizontal lift on a pure tensor `s ⊗ m`, as a sum up to an exponent `k` with
`N ^ k m = 0`. -/
theorem horizontalLift_tmul (u : S) (hN : ∀ m, ∃ n, (N ^ n) m = 0) (s : S) {m : M} {k : ℕ}
    (hk : (N ^ k) m = 0) :
    horizontalLift u hN (s ⊗ₜ m) =
      ∑ i ∈ Finset.range k, ((i.factorial : ℚ)⁻¹ • (u ^ i * s)) ⊗ₜ (N ^ i) m := by
  have hpow (i : ℕ) : ((u • N.baseChange S) ^ i) (s ⊗ₜ m) = (u ^ i * s) ⊗ₜ (N ^ i) m := by
    rw [smul_pow, ← LinearMap.baseChange_pow, LinearMap.smul_apply, LinearMap.baseChange_tmul,
      smul_tmul', smul_eq_mul]
  rw [horizontalLift_def,
    locallyNilpotentExp_apply_eq_sum _ _ (k := k) (by rw [hpow, hk, tmul_zero])]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hpow, smul_tmul']

/-- If `N (N m) = 0`, then the horizontal lift of `m` is `1 ⊗ m + u ⊗ N m`. -/
theorem horizontalLift_one_tmul_of_apply_apply_eq_zero (u : S) (hN : ∀ m, ∃ n, (N ^ n) m = 0)
    {m : M} (hm : N (N m) = 0) : horizontalLift u hN (1 ⊗ₜ m) = 1 ⊗ₜ m + u ⊗ₜ N m := by
  rw [horizontalLift_tmul u hN 1 (k := 2) (by rw [pow_two, mul_apply_eq_comp, hm])]
  simp [Finset.sum_range_succ]

/-- The horizontal lift is natural in the algebra `S` with its element `u`. -/
theorem _root_.AlgHom.rTensor_horizontalLift (f : S →ₐ[L] S') (u : S) (hN : ∀ m, ∃ n, (N ^ n) m = 0)
    (x : S ⊗[L] M) :
    f.toLinearMap.rTensor M (horizontalLift u hN x) =
      horizontalLift (f u) hN (f.toLinearMap.rTensor M x) :=
  map_locallyNilpotentExp _ _ _ (f.toLinearMap.rTensor M) (fun x ↦ by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, AlgHom.rTensor_toLinearMap_apply_smul,
      LinearMap.rTensor_baseChange]) x

/-- The horizontal lift is natural in the module `M` with its monodromy: the scalar extension of a
linear map commuting with the monodromies commutes with the horizontal lifts. -/
theorem _root_.LinearMap.baseChange_horizontalLift {M' : Type*} [AddCommGroup M'] [Module L M']
    {N' : Module.End L M'} (f : M →ₗ[L] M') (hf : ∀ m, f (N m) = N' (f m)) (u : S)
    (hN : ∀ m, ∃ n, (N ^ n) m = 0) (hN' : ∀ m, ∃ n, (N' ^ n) m = 0) (x : S ⊗[L] M) :
    f.baseChange S (horizontalLift u hN x) = horizontalLift u hN' (f.baseChange S x) :=
  map_locallyNilpotentExp _ _ _ (f.baseChange S) (fun x ↦ by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← LinearMap.comp_apply,
      ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
      LinearMap.ext (f := f ∘ₗ N) (g := N' ∘ₗ f) hf]) x

/-- The horizontal lift for `u` in a `ℚ`-algebra `A` preserves every `A`-submodule which is stable
under `N`. -/
theorem horizontalLift_algebraMap_mem_iff {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra A S]
    {Λ : Submodule A (S ⊗[L] M)} (hΛ : ∀ y ∈ Λ, N.baseChange S y ∈ Λ) (a : A)
    (hN : ∀ m, ∃ n, (N ^ n) m = 0) {x : S ⊗[L] M} :
    horizontalLift (algebraMap A S a) hN x ∈ Λ ↔ x ∈ Λ :=
  locallyNilpotentExp_apply_mem_iff _ _ fun y hy ↦ by
    rw [LinearMap.smul_apply, algebraMap_smul]
    exact Λ.smul_mem a (hΛ y hy)

end Lift

/-! ### The operators on horizontal lifts -/

section Operators

variable {E : Type*} [CommRing E] [Algebra E L] {σ : L ≃ₐ[E] L} {c : L} {S : Type*} [CommRing S]
  [Algebra L S] [Algebra ℚ S] (P : PhiNAlgebra σ c S) {M : Type*} [AddCommGroup M] [Module L M]
  {Φ : M →ₛₗ[(σ : L →+* L)] M} {N : Module.End L M} {u : S} (hN : ∀ m, ∃ n, (N ^ n) m = 0)

/-- **The horizontal lift removes the monodromy of `M`**: if `N u = -1`, then `exp(u N_M)` carries
`N_S ⊗ 1` to the diagonal monodromy `N_S ⊗ 1 + 1 ⊗ N_M`. -/
theorem tensorMonodromy_horizontalLift (hu : P.monodromy u = -1) (x : S ⊗[L] M) :
    P.tensorMonodromy N (horizontalLift u hN x) =
      horizontalLift u hN (P.tensorMonodromy 0 x) := by
  let T : Module.End L (S ⊗[L] M) := (u • N.baseChange S).restrictScalars L
  have hT (y : S ⊗[L] M) : ∃ n, (T ^ n) y = 0 :=
    (exists_pow_smul_apply_eq_zero (exists_pow_baseChange_apply_eq_zero hN) u y).imp fun n hn ↦ by
      rwa [← Module.End.restrictScalars_pow, LinearMap.restrictScalars_apply]
  have hlift (y : S ⊗[L] M) : horizontalLift u hN y = locallyNilpotentExp T hT y :=
    map_locallyNilpotentExp _ _ hT (AddMonoidHom.id _) (fun _ ↦ rfl) y
  -- The commutator of `u N_M` with `N_S ⊗ 1` is `1 ⊗ N_M`, which commutes with `u N_M`.
  let g : ℕ → Module.End L (S ⊗[L] M)
    | 0 => P.tensorMonodromy 0
    | 1 => N.lTensor S
    | _ + 2 => 0
  have hg (i : ℕ) : T * g i = g (i + 1) + g i * T := by
    match i with
    | 0 =>
      ext s m
      simp [T, g, smul_tmul', hu, add_tmul, neg_tmul]
    | 1 =>
      ext s m
      simp [T, g, smul_tmul']
    | _ + 2 => simp [g]
  have key := locallyNilpotentExp_apply_eq_sum_of_mul_eq_add T hT hg (k := 2) (x := x) fun i hi _ ↦
    match i, hi with
    | _ + 2, _ => by simp [g]
  rw [hlift, hlift, key]
  simp [g, Finset.sum_range_succ, tensorMonodromy_def]

/-- **The horizontal lift commutes with Frobenius** if `φ u = c u` and `N_M φ_M = c φ_M N_M`. -/
theorem tensorFrobenius_horizontalLift (hu : P.frobenius u = c • u)
    (hΦ : ∀ m, N (Φ m) = c • Φ (N m)) (x : S ⊗[L] M) :
    P.tensorFrobenius Φ (horizontalLift u hN x) = horizontalLift u hN (P.tensorFrobenius Φ x) :=
  map_locallyNilpotentExp _ _ _ (P.tensorFrobenius Φ) (fun x ↦ by
    induction x with
    | tmul s m =>
      simp only [LinearMap.smul_apply, LinearMap.baseChange_tmul, smul_tmul', smul_eq_mul,
        tensorFrobenius_tmul, map_mul, hu, hΦ, tmul_smul, smul_mul_assoc,
        mul_smul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]) x

variable [Algebra E S] [IsScalarTower E L S]

/-- **The horizontal lift identifies horizontal eigenspaces**: `exp(u N_M) x` is horizontal of
Frobenius eigenvalue `a` for the diagonal operators of `(φ_M, N_M)` exactly when `x` is for those
of `(φ_M, 0)`. -/
theorem horizontalLift_mem_horizontalEigenspace_iff (hu : P.monodromy u = -1)
    (hu' : P.frobenius u = c • u) (hΦ : ∀ m, N (Φ m) = c • Φ (N m)) {a : L} {x : S ⊗[L] M} :
    horizontalLift u hN x ∈ P.horizontalEigenspace E Φ N a ↔
      x ∈ P.horizontalEigenspace E Φ 0 a := by
  simp [P.tensorMonodromy_horizontalLift hN hu, P.tensorFrobenius_horizontalLift hN hu' hΦ,
    ← LinearMapClass.map_smul_of_tower (horizontalLift u hN) a x]

variable (E) in
/-- The horizontal lift `exp(u N_M)` as an isomorphism from the horizontal eigenspace for the zero
monodromy on `M` to the one for `N_M`. -/
noncomputable def horizontalEigenspaceEquiv (hu : P.monodromy u = -1)
    (hu' : P.frobenius u = c • u) (hΦ : ∀ m, N (Φ m) = c • Φ (N m)) (a : L) :
    P.horizontalEigenspace E Φ 0 a ≃ₗ[P.horizontalFixedSubalgebra E]
      P.horizontalEigenspace E Φ N a :=
  ((horizontalLift u hN).restrictScalars (P.horizontalFixedSubalgebra E)).ofSubmodules _ _ <|
    Submodule.map_equiv_eq_iff.2 fun _ ↦
      P.horizontalLift_mem_horizontalEigenspace_iff hN hu hu' hΦ

@[simp]
theorem coe_horizontalEigenspaceEquiv_apply (hu : P.monodromy u = -1)
    (hu' : P.frobenius u = c • u) (hΦ : ∀ m, N (Φ m) = c • Φ (N m)) {a : L}
    (x : P.horizontalEigenspace E Φ 0 a) :
    (P.horizontalEigenspaceEquiv E hN hu hu' hΦ a x : S ⊗[L] M) = horizontalLift u hN x := (rfl)

/-- The inverse of `horizontalEigenspaceEquiv` is `exp(-u N_M)`. -/
@[simp]
theorem coe_horizontalEigenspaceEquiv_symm_apply (hu : P.monodromy u = -1)
    (hu' : P.frobenius u = c • u) (hΦ : ∀ m, N (Φ m) = c • Φ (N m)) {a : L}
    (x : P.horizontalEigenspace E Φ N a) :
    ((P.horizontalEigenspaceEquiv E hN hu hu' hΦ a).symm x : S ⊗[L] M) =
      horizontalLift (-u) hN x := by
  obtain ⟨y, rfl⟩ := (P.horizontalEigenspaceEquiv E hN hu hu' hΦ a).surjective x
  simp [← horizontalLift_symm]

end Operators

/-! ### Descent to the kernel of the monodromy of `S` -/

section Kernel

variable {E : Type*} [CommRing E] [Algebra E L] {σ : L ≃ₐ[E] L} {c : L} {S₀ S : Type*}
  [CommRing S₀] [Algebra L S₀] [Algebra E S₀] [IsScalarTower E L S₀] [CommRing S] [Algebra L S]
  [Algebra E S] [IsScalarTower E L S] (P : PhiNAlgebra σ c S) {φ₀ : S₀ →+* S₀}
  (hφ₀ : ∀ a : L, φ₀ (algebraMap L S₀ a) = algebraMap L S₀ (σ a)) {j : S₀ →ₐ[L] S}
  {M : Type*} [AddCommGroup M] [Module L M] [Module.Flat L M] {Φ : M →ₛₗ[(σ : L →+* L)] M}
  {N : Module.End L M}

/-- Let `M` be flat over `L`, and let `S₀ → S` be an injective map commuting with the Frobenii, with
values in the kernel of the monodromy. Then a vector of `S₀ ⊗[L] M` is a Frobenius eigenvector
exactly when its image in `S ⊗[L] M` lies in the horizontal eigenspace for the zero monodromy on
`M`. -/
theorem rTensor_mem_horizontalEigenspace_iff (hj : Function.Injective j)
    (hjφ : ∀ s, j (φ₀ s) = P.frobenius (j s)) (hjN : ∀ s, P.monodromy (j s) = 0) {a : L}
    {y : S₀ ⊗[L] M} :
    j.toLinearMap.rTensor M y ∈ P.horizontalEigenspace E Φ 0 a ↔
      y ∈ (ofFrobenius c φ₀ hφ₀).horizontalEigenspace E Φ 0 a := by
  have h₁ : P.tensorMonodromy 0 (j.toLinearMap.rTensor M y) = 0 := by
    induction y with
    | tmul s m => simp [hjN]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  have h₂ : P.tensorFrobenius Φ (j.toLinearMap.rTensor M y) =
      j.toLinearMap.rTensor M ((ofFrobenius c φ₀ hφ₀).tensorFrobenius Φ y) := by
    clear h₁
    induction y with
    | tmul s m => simp [hjφ]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [mem_horizontalEigenspace_iff, mem_horizontalEigenspace_ofFrobenius_zero_iff, h₁, h₂,
    ← map_smul,
    (Module.Flat.rTensor_preserves_injective_linearMap (M := M) j.toLinearMap hj).eq_iff]
  simp

variable [Algebra ℚ S] {u : S}

variable (E) in
/-- **Horizontal eigenspaces over the kernel of the monodromy.** Let `S` be a `ℚ`-algebra, let `S₀`
be the kernel of its monodromy, with its Frobenius, and let `u ∈ S` satisfy `N u = -1` and
`φ u = c u`. For `M` flat over `L` and a locally nilpotent `N_M` with `N_M φ_M = c φ_M N_M`, the map
`y ↦ exp(u N_M) y` is an isomorphism of `E`-modules

`(S₀ ⊗[L] M)^{φ = a} ≃ (S ⊗[L] M)^{N = 0, φ = a}`.

For `S = B_st` and `S₀ = B_cris` this is Colmez and Nizioł's removal of the monodromy. -/
noncomputable def horizontalEigenspaceEquivOfKer (hj : Function.Injective j)
    (hjφ : ∀ s, j (φ₀ s) = P.frobenius (j s))
    (hjN : ∀ s, P.monodromy s = 0 ↔ ∃ s₀, j s₀ = s) (hN : ∀ m, ∃ n, (N ^ n) m = 0)
    (hu : P.monodromy u = -1) (hu' : P.frobenius u = c • u)
    (hΦ : ∀ m, N (Φ m) = c • Φ (N m)) (a : L) :
    (ofFrobenius c φ₀ hφ₀).horizontalEigenspace E Φ 0 a ≃ₗ[E]
      P.horizontalEigenspace E Φ N a :=
  let f : S₀ ⊗[L] M →ₗ[E] S ⊗[L] M := (j.toLinearMap.rTensor M).restrictScalars E
  let p := ((ofFrobenius c φ₀ hφ₀).horizontalEigenspace E Φ 0 a).restrictScalars E
  let q := (P.horizontalEigenspace E Φ 0 a).restrictScalars E
  have hpq : p = q.comap f := Submodule.ext fun _ ↦
    (P.rTensor_mem_horizontalEigenspace_iff hφ₀ hj hjφ fun s ↦ (hjN _).2 ⟨s, rfl⟩).symm
  have hf : Function.Injective f := by
    simpa [f] using Module.Flat.rTensor_preserves_injective_linearMap (M := M) j.toLinearMap hj
  have hexact : Function.Exact j.toLinearMap P.monodromy.toLinearMap :=
    LinearMap.exact_iff.2 <| by ext s; simpa using hjN s
  have hq : q ≤ LinearMap.range f := IsMemLE.le_iff_mem_imp_mem.2 fun x hx ↦ by
    have hx' : P.monodromy.toLinearMap.rTensor M x = 0 := by
      simpa [tensorMonodromy_def] using (P.mem_horizontalEigenspace_iff.1 hx).1
    simpa [f] using (Module.Flat.rTensor_exact M hexact x).1 hx'
  ((Submodule.restrictScalarsEquiv E _ _ _).symm.restrictScalars E).trans <|
    (LinearEquiv.ofEq p _ hpq).trans <| (Submodule.comap_equiv_self_of_inj_of_le hf hq).trans <|
      ((Submodule.restrictScalarsEquiv E _ _ _).trans
        (P.horizontalEigenspaceEquiv E hN hu hu' hΦ a)).restrictScalars E

@[simp]
theorem coe_horizontalEigenspaceEquivOfKer_apply (hj : Function.Injective j)
    (hjφ : ∀ s, j (φ₀ s) = P.frobenius (j s))
    (hjN : ∀ s, P.monodromy s = 0 ↔ ∃ s₀, j s₀ = s) (hN : ∀ m, ∃ n, (N ^ n) m = 0)
    (hu : P.monodromy u = -1) (hu' : P.frobenius u = c • u)
    (hΦ : ∀ m, N (Φ m) = c • Φ (N m)) {a : L}
    (y : (ofFrobenius c φ₀ hφ₀).horizontalEigenspace E Φ 0 a) :
    (P.horizontalEigenspaceEquivOfKer E hφ₀ hj hjφ hjN hN hu hu' hΦ a y : S ⊗[L] M) =
      horizontalLift u hN (j.toLinearMap.rTensor M y) := by
  -- Restricting the scalars of a submodule does not change the underlying vectors.
  have h₁ (x : (P.horizontalEigenspace E Φ 0 a).restrictScalars E) :
      (Submodule.restrictScalarsEquiv E _ _ _ x : S ⊗[L] M) = x := rfl
  have h₂ : ((Submodule.restrictScalarsEquiv E _ _ _).symm y : S₀ ⊗[L] M) = y := rfl
  simp only [horizontalEigenspaceEquivOfKer, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply, coe_horizontalEigenspaceEquiv_apply, h₁,
    Submodule.comap_equiv_self_of_inj_of_le_apply, LinearMap.codRestrict_apply,
    LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_ofEq_apply, h₂,
    LinearMap.restrictScalars_apply]

/-- The inverse of `horizontalEigenspaceEquivOfKer`, followed by the inclusion of `S₀ ⊗[L] M` in
`S ⊗[L] M`, is `exp(-u N_M)`. -/
@[simp]
theorem rTensor_coe_horizontalEigenspaceEquivOfKer_symm_apply (hj : Function.Injective j)
    (hjφ : ∀ s, j (φ₀ s) = P.frobenius (j s))
    (hjN : ∀ s, P.monodromy s = 0 ↔ ∃ s₀, j s₀ = s) (hN : ∀ m, ∃ n, (N ^ n) m = 0)
    (hu : P.monodromy u = -1) (hu' : P.frobenius u = c • u)
    (hΦ : ∀ m, N (Φ m) = c • Φ (N m)) {a : L} (x : P.horizontalEigenspace E Φ N a) :
    j.toLinearMap.rTensor M
        ((P.horizontalEigenspaceEquivOfKer E hφ₀ hj hjφ hjN hN hu hu' hΦ a).symm x) =
      horizontalLift (-u) hN x := by
  obtain ⟨y, rfl⟩ := (P.horizontalEigenspaceEquivOfKer E hφ₀ hj hjφ hjN hN hu hu' hΦ a).surjective x
  simp [← horizontalLift_symm]

end Kernel

/-! ### The case of an adjoined logarithm -/

section AdjoinLog

variable {E : Type*} [CommRing E] [Algebra E L] {σ : L ≃ₐ[E] L} {c : L} {S₀ : Type*}
  [CommRing S₀] [Algebra L S₀] [Algebra E S₀] [IsScalarTower E L S₀] [Algebra ℚ S₀]
  {φ₀ : S₀ →+* S₀} (hφ₀ : ∀ a : L, φ₀ (algebraMap L S₀ a) = algebraMap L S₀ (σ a))
  {M : Type*} [AddCommGroup M] [Module L M] [Module.Flat L M] {Φ : M →ₛₗ[(σ : L →+* L)] M}
  {N : Module.End L M}

open Polynomial in
variable (E) in
/-- **Untwisting over `S₀[X]`.** For a `ℚ`-algebra `S₀`, the ring `S₀[X]` with `φ(X) = c X` and
`N = -d/dX`, a module `M` flat over `L`, and a locally nilpotent `N_M` with `N_M φ_M = c φ_M N_M`,
the map `y ↦ exp(X N_M) y` is an isomorphism
`(S₀ ⊗[L] M)^{φ = a} ≃ (S₀[X] ⊗[L] M)^{N = 0, φ = a}`. For `S₀ = B_cris` it is
`(B_cris ⊗ M)^{φ = a} ≃ (B_st ⊗ M)^{N = 0, φ = a}`. -/
noncomputable def adjoinLogEigenspaceEquiv (hN : ∀ m, ∃ n, (N ^ n) m = 0)
    (hΦ : ∀ m, N (Φ m) = c • Φ (N m)) (a : L) :
    (ofFrobenius c φ₀ hφ₀).horizontalEigenspace E Φ 0 a ≃ₗ[E]
      (adjoinLog c φ₀ hφ₀).horizontalEigenspace E Φ N a :=
  have : HasUniqueDiv S₀ := .of_module_rat S₀
  (adjoinLog c φ₀ hφ₀).horizontalEigenspaceEquivOfKer E hφ₀ (j := CAlgHom) (u := X)
    ((injective_iff_map_eq_zero _).2 <| by simp) (by simp)
    (fun _ ↦ by simp only [adjoinLog_monodromy_eq_zero_iff hφ₀, CAlgHom_apply]) hN (by simp)
    (adjoinLog_frobenius_X hφ₀) hΦ a

open Polynomial in
@[simp]
theorem coe_adjoinLogEigenspaceEquiv_apply (hN : ∀ m, ∃ n, (N ^ n) m = 0)
    (hΦ : ∀ m, N (Φ m) = c • Φ (N m)) {a : L}
    (y : (ofFrobenius c φ₀ hφ₀).horizontalEigenspace E Φ 0 a) :
    (adjoinLogEigenspaceEquiv E hφ₀ hN hΦ a y : S₀[X] ⊗[L] M) =
      horizontalLift X hN ((CAlgHom : S₀ →ₐ[L] S₀[X]).toLinearMap.rTensor M y) := by
  simp [adjoinLogEigenspaceEquiv]

open Polynomial in
/-- The inverse of `adjoinLogEigenspaceEquiv`, followed by the inclusion of `S₀ ⊗[L] M` in
`S₀[X] ⊗[L] M`, is `exp(-X N_M)`. -/
@[simp]
theorem rTensor_coe_adjoinLogEigenspaceEquiv_symm_apply (hN : ∀ m, ∃ n, (N ^ n) m = 0)
    (hΦ : ∀ m, N (Φ m) = c • Φ (N m)) {a : L}
    (x : (adjoinLog c φ₀ hφ₀).horizontalEigenspace E Φ N a) :
    (CAlgHom : S₀ →ₐ[L] S₀[X]).toLinearMap.rTensor M
        ((adjoinLogEigenspaceEquiv E hφ₀ hN hΦ a).symm x) = horizontalLift (-X) hN x := by
  obtain ⟨y, rfl⟩ := (adjoinLogEigenspaceEquiv E hφ₀ hN hΦ a).surjective x
  simp [← horizontalLift_symm]

end AdjoinLog

end PhiNAlgebra

end TauCeti
