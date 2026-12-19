/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Bialgebra
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.HallInner
public import TauCeti.RingTheory.NoncommSymmetricFunction.Ribbon
public import TauCeti.RingTheory.NoncommSymmetricFunction.SymmetricFunction
import TauCeti.RingTheory.MvPolynomial.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MultiplicativeBasis

/-!
# The pairing of the noncommutative symmetric and the quasisymmetric functions

The noncommutative symmetric functions `NSym` and the quasisymmetric functions `QSym_R` over a
commutative semiring `R` are paired by the bilinear form for which the complete products `H_α` and
the monomial quasisymmetric functions `M_α` are dual bases, `⟨H_α, M_β⟩ = δ_(αβ)`.

Pairing with `H_α` reads off a coefficient. More generally, for an exponent vector `a` on the
alphabet `Fin d`, pairing with the ordered product `H_(a_0) ⋯ H_(a_(d-1))` is taking the coefficient
of `x^a` in the specialization of a quasisymmetric function to `d` variables
(`TauCeti.NoncommSymmetricFunction.pairing_prod_ofFn_hsymm`). Three properties of the pairing are
read off from this description.

* The multiplication of `QSym_R` is dual to the comultiplication of `NSym`:
  `⟨a, f g⟩ = ∑ ⟨a₍₁₎, f⟩ ⟨a₍₂₎, g⟩`. Both `Δ(H_(a_0) ⋯ H_(a_(d-1)))` and the coefficient of `x^a`
  in a product are sums over the splittings `a = b + c`.
* The multiplication of `NSym` is dual to the comultiplication of `QSym_R`:
  `⟨a b, f⟩ = ∑ ⟨a, f₍₁₎⟩ ⟨b, f₍₂₎⟩`. The product of `H_(s_0) ⋯ H_(s_(d-1))` and
  `H_(t_0) ⋯ H_(t_(e-1))` is the ordered product for the concatenated exponent vector on
  `Fin (d + e)`, and `Δ` splits that alphabet into its first `d` and its last `e` letters.
* Over a commutative ring, the projection `π : NSym → Λ_R` onto the symmetric functions is adjoint
  to the inclusion `ι : Λ_R → QSym_R`: `⟨π(a), f⟩ = ⟨a, ι(f)⟩`, with the Hall inner product on the
  left. Pairing with a product of complete homogeneous symmetric functions also reads off a
  coefficient.

With the dual equations `⟨a, 1⟩ = ε(a)` and `⟨1, f⟩ = ε(f)` for the units and counits, the first
two make the pairing a Hopf pairing.

The pairing is perfect in each degree, and different degrees are orthogonal. Over a commutative
ring the ribbon functions `R_α` and the fundamental quasisymmetric functions `F_α` are dual bases as
well, `⟨R_α, F_β⟩ = δ_(αβ)`.

## Main definitions

* `TauCeti.NoncommSymmetricFunction.pairing R`: the pairing `NSym × QSym_R → R`.

## Main results

* `TauCeti.NoncommSymmetricFunction.pairing_basisHsymm_monomialBasis`: `⟨H_α, M_β⟩ = δ_(αβ)`.
* `TauCeti.NoncommSymmetricFunction.pairing_hsymmComposition`,
  `TauCeti.NoncommSymmetricFunction.pairing_of_stableMonomialQuasisymmetric`: pairing with `H_α` is
  the coordinate at `M_α`, and pairing with `M_α` is the coordinate at `H_α`.
* `TauCeti.NoncommSymmetricFunction.pairing_prod_ofFn_hsymm`: pairing with `H_(a_0) ⋯ H_(a_(d-1))`
  is the coefficient of `x^a`.
* `TauCeti.NoncommSymmetricFunction.pairing_mul_right`: `⟨a, f g⟩ = ∑ ⟨a₍₁₎, f⟩ ⟨a₍₂₎, g⟩`.
* `TauCeti.NoncommSymmetricFunction.pairing_mul_left`: `⟨a b, f⟩ = ∑ ⟨a, f₍₁₎⟩ ⟨b, f₍₂₎⟩`.
* `TauCeti.NoncommSymmetricFunction.pairing_one_right`,
  `TauCeti.NoncommSymmetricFunction.pairing_one_left`: `⟨a, 1⟩ = ε(a)` and `⟨1, f⟩ = ε(f)`.
* `TauCeti.NoncommSymmetricFunction.isPerfPair_pairing_homogeneous`,
  `TauCeti.NoncommSymmetricFunction.nondegenerate_pairing`: the pairing is perfect in each degree,
  and nondegenerate.
* `TauCeti.NoncommSymmetricFunction.pairing_of_eq_zero_of_ne_of_mem`: different degrees are
  orthogonal.
* `TauCeti.NoncommSymmetricFunction.pairing_basisRibbon_fundamentalBasis`: `⟨R_α, F_β⟩ = δ_(αβ)`.
* `TauCeti.NoncommSymmetricFunction.pairing_ribbon`,
  `TauCeti.NoncommSymmetricFunction.pairing_of_stableFundamentalQuasisymmetric`: pairing with `R_α`
  is the coordinate at `F_α`, and pairing with `F_α` is the coordinate at `R_α`.
* `TauCeti.NoncommSymmetricFunction.hallInner_toSymmetricFunction`: `⟨π(a), f⟩ = ⟨a, ι(f)⟩`.

## References

* I. M. Gelfand, D. Krob, A. Lascoux, B. Leclerc, V. S. Retakh and J.-Y. Thibon,
  *Noncommutative symmetric functions*, Adv. Math. 112 (1995), 218–348, §6.
* C. Malvenuto and C. Reutenauer, *Duality between quasi-symmetric functions and the Solomon descent
  algebra*, J. Algebra 177 (1995), 967–982.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, §5.4,
  Theorem 5.4.2 and Corollary 5.4.3.
-/

public section

open MvPolynomial TensorProduct

namespace TauCeti

namespace NoncommSymmetricFunction

section CommSemiring

variable (R : Type*) [CommSemiring R] {n : ℕ}

/-- **The pairing `NSym × QSym_R → R`** of the noncommutative symmetric functions with the
quasisymmetric functions: the bilinear form for which the bases `H_α` and `M_α` are dual,
`⟨H_α, M_β⟩ = δ_(αβ)`. -/
noncomputable def pairing : NoncommSymmetricFunction R →ₗ[R] QuasisymmetricFunction R →ₗ[R] R :=
  (basisHsymm R).constr R (QuasisymmetricFunction.monomialBasis R).coord

variable {R}

/-- **Pairing with `H_α` is the coordinate at `M_α`** in the monomial basis of `QSym_R`. -/
@[simp]
theorem pairing_hsymmComposition (α : Composition n) (f : QuasisymmetricFunction R) :
    pairing R (hsymmComposition R α) f =
      (QuasisymmetricFunction.monomialBasis R).repr f ⟨n, α⟩ := by
  rw [← basisHsymm_apply R ⟨n, α⟩, pairing, Module.Basis.constr_basis, Module.Basis.coord_apply]

/-- **The bases `H_α` and `M_α` are dual**: `⟨H_α, M_β⟩ = δ_(αβ)`, for compositions `α` and `β` of
any sizes. -/
theorem pairing_basisHsymm_monomialBasis (α β : Σ n, Composition n) :
    pairing R (basisHsymm R α) (QuasisymmetricFunction.monomialBasis R β) =
      if α = β then 1 else 0 := by
  rw [basisHsymm_apply, pairing_hsymmComposition, Module.Basis.repr_self, Finsupp.single_apply]

/-- If a basis `b` of `NSym` is dual to a family `c` in `QSym_R`, then pairing with `c i` is the
coordinate at `b i`. -/
private theorem pairing_eq_repr_of_dual {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι R (NoncommSymmetricFunction R)) (c : ι → QuasisymmetricFunction R)
    (h : ∀ i j, pairing R (b i) (c j) = if i = j then 1 else 0)
    (a : NoncommSymmetricFunction R) (i : ι) : pairing R a (c i) = b.repr a i := by
  have hc : (pairing R).flip (c i) = b.coord i := b.ext fun j => by
    rw [LinearMap.flip_apply, h, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  exact LinearMap.congr_fun hc a

/-- **Pairing with `M_α` is the coordinate at `H_α`** in the basis `H_α` of `NSym`. -/
@[simp]
theorem pairing_of_stableMonomialQuasisymmetric (a : NoncommSymmetricFunction R)
    (α : Composition n) :
    pairing R a (DirectSum.of _ n (stableMonomialQuasisymmetric R α)) =
      (basisHsymm R).repr a ⟨n, α⟩ := by
  classical
  simpa using pairing_eq_repr_of_dual (basisHsymm R) (QuasisymmetricFunction.monomialBasis R)
    pairing_basisHsymm_monomialBasis a ⟨n, α⟩

/-- **Pairing with a product of complete functions reads off a coefficient**: for an exponent vector
`a` on the alphabet `Fin d`, `⟨H_(a_0) ⋯ H_(a_(d-1)), f⟩` is the coefficient of `x^a` in the
specialization of `f` to `d` variables. -/
theorem pairing_prod_ofFn_hsymm {d : ℕ} (a : Fin d →₀ ℕ) (f : QuasisymmetricFunction R) :
    pairing R (List.ofFn fun i => hsymm R (a i)).prod f =
      (QuasisymmetricFunction.specialization R d f).coeff a := by
  rw [prod_ofFn_hsymm R a rfl, pairing_hsymmComposition,
    QuasisymmetricFunction.coeff_specialization]

/-- `⟨H_n, f⟩` is the coefficient of `xⁿ` in the specialization of `f` to one variable `x`. -/
theorem pairing_hsymm (n : ℕ) (f : QuasisymmetricFunction R) :
    pairing R (hsymm R n) f =
      (QuasisymmetricFunction.specialization R 1 f).coeff (Finsupp.single 0 n) := by
  simpa using pairing_prod_ofFn_hsymm (Finsupp.single (0 : Fin 1) n) f

/-! ### The Hopf pairing equations for the multiplication of `QSym_R` -/

/-- **The multiplication of `QSym_R` is dual to the comultiplication of `NSym`**:
`⟨a, f g⟩ = ∑ ⟨a₍₁₎, f⟩ ⟨a₍₂₎, g⟩`. -/
theorem pairing_mul_right (a : NoncommSymmetricFunction R) (f g : QuasisymmetricFunction R) :
    pairing R a (f * g) = LinearMap.mul' R R (TensorProduct.map ((pairing R).flip f)
      ((pairing R).flip g) (Coalgebra.comul a)) := by
  classical
  have h : (pairing R).flip (f * g) = LinearMap.mul' R R ∘ₗ
      TensorProduct.map ((pairing R).flip f) ((pairing R).flip g) ∘ₗ Coalgebra.comul :=
    linearMap_ext_prod_ofFn_hsymm R fun d e => by
      simp [comul_prod_ofFn_hsymm, pairing_prod_ofFn_hsymm, coeff_mul]
  exact LinearMap.congr_fun h a

/-- **The unit of `QSym_R` is dual to the counit of `NSym`**: `⟨a, 1⟩ = ε(a)`. -/
@[simp]
theorem pairing_one_right (a : NoncommSymmetricFunction R) :
    pairing R a 1 = Coalgebra.counit (R := R) a := by
  classical
  have h : (pairing R).flip 1 = Coalgebra.counit := linearMap_ext_prod_ofFn_hsymm R fun d e => by
    rw [LinearMap.flip_apply, pairing_prod_ofFn_hsymm, map_one, coeff_one,
      prod_ofFn_hsymm R e rfl, counit_hsymmComposition]
    exact if_congr (by rw [Finsupp.degree_eq_zero_iff, eq_comm]) rfl rfl
  exact LinearMap.congr_fun h a

/-! ### The Hopf pairing equations for the multiplication of `NSym` -/

/-- Pairing `H_(s_0) ⋯ H_(s_(d-1)) ⊗ H_(t_0) ⋯ H_(t_(e-1))` with an element of `QSym_R ⊗ QSym_R`
reads off the coefficient of `x^s y^t` in its specialization to the alphabets `Fin d` and
`Fin e`. -/
private theorem mul'_map_pairing_prod_ofFn_hsymm {d e : ℕ} (s : Fin d →₀ ℕ) (t : Fin e →₀ ℕ)
    (z : QuasisymmetricFunction R ⊗[R] QuasisymmetricFunction R) :
    LinearMap.mul' R R (TensorProduct.map (pairing R (List.ofFn fun i => hsymm R (s i)).prod)
      (pairing R (List.ofFn fun j => hsymm R (t j)).prod) z) =
      (QuasisymmetricFunction.splitSpecialization R d e z).coeff (s.sumElim t) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [map_tmul, LinearMap.mul'_apply, pairing_prod_ofFn_hsymm, pairing_prod_ofFn_hsymm,
      QuasisymmetricFunction.splitSpecialization_tmul, coeff_sumElim_rename_inl_mul_rename_inr]
  | add z z' hz hz' =>
    rw [map_add, map_add, map_add, AddMonoidAlgebra.coeff_add, add_apply, hz, hz']

/-- `⟨H_(s_0) ⋯ H_(s_(d-1)) H_(t_0) ⋯ H_(t_(e-1)), f⟩` is the coefficient of `x^s y^t` in the
specialization of `Δ f` to the alphabets `Fin d` and `Fin e`: the product concatenates the exponent
vectors, and `Δ` splits the alphabet `Fin (d + e)` into an initial and a final segment. -/
private theorem pairing_prod_ofFn_hsymm_mul_prod_ofFn_hsymm {d e : ℕ} (s : Fin d →₀ ℕ)
    (t : Fin e →₀ ℕ) (f : QuasisymmetricFunction R) :
    pairing R ((List.ofFn fun i => hsymm R (s i)).prod * (List.ofFn fun j => hsymm R (t j)).prod)
      f = (QuasisymmetricFunction.splitSpecialization R d e (Coalgebra.comul f)).coeff
        (s.sumElim t) := by
  set c : Fin (d + e) →₀ ℕ := (s.sumElim t).equivMapDomain finSumFinEquiv
  have hprod : (List.ofFn fun i => hsymm R (s i)).prod * (List.ofFn fun j => hsymm R (t j)).prod =
      (List.ofFn fun k => hsymm R (c k)).prod := by
    rw [← List.prod_append, ← List.ofFn_fin_append]
    congr 2
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [c]
  have hc : s.sumElim t = c.mapDomain finSumFinEquiv.symm := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain]
    ext x
    simp [c]
  rw [hprod, pairing_prod_ofFn_hsymm, QuasisymmetricFunction.splitSpecialization_comul, hc,
    coeff_rename_mapDomain _ finSumFinEquiv.symm.injective]

/-- **The multiplication of `NSym` is dual to the comultiplication of `QSym_R`**:
`⟨a b, f⟩ = ∑ ⟨a, f₍₁₎⟩ ⟨b, f₍₂₎⟩`. -/
theorem pairing_mul_left (a b : NoncommSymmetricFunction R) (f : QuasisymmetricFunction R) :
    pairing R (a * b) f = LinearMap.mul' R R (TensorProduct.map (pairing R a) (pairing R b)
      (Coalgebra.comul f)) := by
  have h : (LinearMap.mul R (NoncommSymmetricFunction R)).compr₂ ((pairing R).flip f) =
      ((TensorProduct.mapBilinear (RingHom.id R) _ _ R R).compl₁₂ (pairing R) (pairing R)).compr₂
        (LinearMap.mul' R R ∘ₗ LinearMap.applyₗ (Coalgebra.comul f)) :=
    linearMap_ext_prod_ofFn_hsymm R fun d s => linearMap_ext_prod_ofFn_hsymm R fun e t => by
      simp [pairing_prod_ofFn_hsymm_mul_prod_ofFn_hsymm, mul'_map_pairing_prod_ofFn_hsymm]
  exact LinearMap.congr_fun₂ h a b

/-- **The unit of `NSym` is dual to the counit of `QSym_R`**: `⟨1, f⟩ = ε(f)`, the constant term
of `f`. -/
@[simp]
theorem pairing_one_left (f : QuasisymmetricFunction R) :
    pairing R 1 f = Coalgebra.counit (R := R) f := by
  rw [← coeff_zero_C (σ := Fin 0) (Coalgebra.counit (R := R) f), QuasisymmetricFunction.C_counit]
  simpa using pairing_prod_ofFn_hsymm (0 : Fin 0 →₀ ℕ) f

/-! ### Degrees and nondegeneracy -/

/-- **Different degrees are orthogonal**: `⟨a, f⟩ = 0` for `a` of degree `m` and `f` of degree
`n ≠ m`. -/
theorem pairing_of_eq_zero_of_ne_of_mem {m : ℕ} (hmn : m ≠ n) {a : NoncommSymmetricFunction R}
    (ha : a ∈ homogeneousSubmodule R m) (f : stableQuasisymmetricSubmodule R n) :
    pairing R a (DirectSum.of _ n f) = 0 := by
  rw [homogeneousSubmodule_def] at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, rfl⟩ := hx
    simp [DirectSum.of_eq_of_ne _ _ _ hmn]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx]

variable (R n) in
/-- **The pairing is perfect in each degree**: it restricts to a perfect pairing between the
noncommutative symmetric functions and the quasisymmetric functions of degree `n`. -/
theorem isPerfPair_pairing_homogeneous :
    ((pairing R).compl₁₂ (homogeneousSubmodule R n).subtype
      (DirectSum.lof R ℕ (fun n => stableQuasisymmetricSubmodule R n) n)).IsPerfPair := by
  classical
  -- It sends the basis `H_α` to the dual basis of the `M_α`.
  let e := (basisHomogeneousSubmodule R n).equiv
    (stableMonomialQuasisymmetricBasis R n).dualBasis (.refl _)
  have h : (pairing R).compl₁₂ (homogeneousSubmodule R n).subtype
      (DirectSum.lof R ℕ (fun n => stableQuasisymmetricSubmodule R n) n) = e.toLinearMap :=
    (basisHomogeneousSubmodule R n).ext fun α => LinearMap.ext fun f => by
      simp [e, DirectSum.lof_eq_of]
  exact .of_bijective _ (h ▸ e.bijective)

variable (R) in
/-- **The pairing is nondegenerate**: an element of either side that is orthogonal to the whole
other side vanishes. -/
theorem nondegenerate_pairing : (pairing R).Nondegenerate := by
  refine ⟨fun a ha => (basisHsymm R).ext_elem fun α => ?_,
    fun f hf => (QuasisymmetricFunction.monomialBasis R).ext_elem fun α => ?_⟩
  · rw [← pairing_of_stableMonomialQuasisymmetric, ha, map_zero, zero_apply]
  · rw [← pairing_hsymmComposition, hf, map_zero, zero_apply]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] {n : ℕ}

/-! ### The ribbon and the fundamental basis -/

/-- **Pairing with `R_α` is the coordinate at `F_α`** in the fundamental basis of `QSym_R`. -/
@[simp]
theorem pairing_ribbon (α : Composition n) (f : QuasisymmetricFunction R) :
    pairing R (ribbon R α) f = (QuasisymmetricFunction.fundamentalBasis R).repr f ⟨n, α⟩ := by
  simp [ribbon_def, stableFundamentalQuasisymmetricBasis_repr_apply]

/-- **The ribbon and the fundamental basis are dual**: `⟨R_α, F_β⟩ = δ_(αβ)`, for compositions `α`
and `β` of any sizes. -/
theorem pairing_basisRibbon_fundamentalBasis (α β : Σ n, Composition n) :
    pairing R (basisRibbon R α) (QuasisymmetricFunction.fundamentalBasis R β) =
      if α = β then 1 else 0 := by
  rw [basisRibbon_apply, pairing_ribbon, Module.Basis.repr_self, Finsupp.single_apply]

/-- **Pairing with `F_α` is the coordinate at `R_α`** in the ribbon basis of `NSym`. -/
@[simp]
theorem pairing_of_stableFundamentalQuasisymmetric (a : NoncommSymmetricFunction R)
    (α : Composition n) :
    pairing R a (DirectSum.of _ n (stableFundamentalQuasisymmetric R α)) =
      (basisRibbon R).repr a ⟨n, α⟩ := by
  classical
  simpa using pairing_eq_repr_of_dual (basisRibbon R) (QuasisymmetricFunction.fundamentalBasis R)
    pairing_basisRibbon_fundamentalBasis a ⟨n, α⟩

/-! ### The adjunction with the Hall inner product -/

/-- **The projection `π : NSym → Λ_R` is adjoint to the inclusion `ι : Λ_R → QSym_R`**:
`⟨π(a), f⟩ = ⟨a, ι(f)⟩`, with the Hall inner product on the left and the pairing of `NSym` with
`QSym_R` on the right. -/
theorem hallInner_toSymmetricFunction (a : NoncommSymmetricFunction R) (f : SymmetricFunction R) :
    SymmetricFunction.hallInner R (toSymmetricFunction R a) f =
      pairing R a (SymmetricFunction.toQuasisymmetricFunction R f) := by
  have h : (SymmetricFunction.hallInner R).flip f ∘ₗ (toSymmetricFunction R).toLinearMap =
      (pairing R).flip (SymmetricFunction.toQuasisymmetricFunction R f) :=
    linearMap_ext_prod_ofFn_hsymm R fun d e => by
      simp [pairing_prod_ofFn_hsymm, map_list_prod, List.map_ofFn, List.prod_ofFn,
        SymmetricFunction.hallInner_prod_of_stableHsymm]
  exact LinearMap.congr_fun h a

end CommRing

end NoncommSymmetricFunction

end TauCeti
