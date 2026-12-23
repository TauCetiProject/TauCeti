/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZMod
public import TauCeti.RepresentationTheory.NormSplit.EquivariantCount

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.Module.ZMod.Extend

/-!
# Equivariant maps given by symbols

Let a finite group `Δ` act on abelian groups `E` and `V`, with `V` an `𝔽_ℓ`-vector space, and let
`b : E →+ ι → 𝔽_ℓ` be a family of symbols. For `a : ι → V` and a `Δ`-fixed `c : V`, the map
`(y, k) ↦ ∑ (i, δ), b (δ • y) i • δ⁻¹ • a i + k • c` on `E × ℤ` is `Δ`-equivariant, `Δ` acting
trivially on `ℤ`. If `V` has a Higman trace and every equivariant map kills the `y` all of whose
translates have zero symbols, then every equivariant map arises in this way.

## Main definitions and results

* `TauCeti.equivariantHoms Δ E V`: the `Δ`-equivariant additive maps `E × ℤ → V`.
* `TauCeti.symbolsToEquivariantHoms`: the map
  `(a, c) ↦ ((y, k) ↦ ∑ (i, δ), b (δ • y) i • δ⁻¹ • a i + k • c)`.
* `TauCeti.symbolsToEquivariantHoms_surjective`: every equivariant map is given by symbols.
* `TauCeti.mem_ker_symbolsToEquivariantHoms_iff`: the kernel consists of the `(a, 0)` with
  `∑ (i, δ), b (δ • y) i • δ⁻¹ • a i = 0` for all `y`.
* `TauCeti.apply_eq_zero_of_map_smul_of_shiftedSymbols_eq_zero`,
  `TauCeti.apply_eq_zero_of_map_smul_of_isOfFinAddOrder`: conditions under which equivariant maps
  `E → V` kill the elements with zero symbols, or the torsion;
  `TauCeti.apply_eq_zero_of_mem_equivariantHoms_of_shiftedSymbols_eq_zero`,
  `TauCeti.apply_eq_zero_of_mem_equivariantHoms_of_isOfFinAddOrder`: the same on `E × ℤ`.
* `TauCeti.natCard_equivariantHoms_torsion_le_ker_eq_natCard_equivariant`: for a Higman-projective
  `V`, when `E × ℤ` has rank at most `#Z` and carries independent forms permuted like a finite
  `Δ`-set `Z`, the equivariant maps killing torsion are as many as the equivariant maps `Z → V`.

## References

The symbol map and its surjectivity follow `symbolIntertwiningMap` and
`mem_range_symbolIntertwiningMap` in `src/Lib/ClassField/GreenbergWiles/CocycleCounts.lean`,
folder `grh` of leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0, descended from
https://github.com/lsernau/grh-lean). `apply_eq_zero_of_map_smul_of_isOfFinAddOrder` follows
`torsion_le_ker_of_map_act_eq` in the same file.
-/

public noncomputable section

namespace TauCeti

variable {Δ : Type*} [Group Δ] {E : Type*} [AddCommGroup E] [DistribMulAction Δ E]
  {V : Type*} [AddCommGroup V] [DistribMulAction Δ V] {ℓ : ℕ} [Module (ZMod ℓ) V]
  {ι : Type*}

variable (Δ) in
/-- The symbols of the translates: `y ↦ ((i, δ) ↦ b (δ • y) i)`. -/
def shiftedSymbols (b : E →+ ι → ZMod ℓ) : E →+ ι × Δ → ZMod ℓ where
  toFun y θ := b (θ.2 • y) θ.1
  map_zero' := by ext θ; simp
  map_add' y y' := by ext θ; simp [smul_add]

omit [DistribMulAction Δ V] [Module (ZMod ℓ) V] in
/-- The symbol of a translate. -/
@[simp]
theorem shiftedSymbols_apply (b : E →+ ι → ZMod ℓ) (y : E) (θ : ι × Δ) :
    shiftedSymbols Δ b y θ = b (θ.2 • y) θ.1 := by
  simp [shiftedSymbols]

variable [Fintype Δ] [Fintype ι]

variable (Δ) in
/-- The additive map `(y, k) ↦ ∑ (i, δ), b (δ • y) i • δ⁻¹ • a i + k • c` on `E × ℤ`. -/
def symbolHom (b : E →+ ι → ZMod ℓ) (a : ι → V) (c : V) : E × ℤ →+ V where
  toFun p := ∑ θ : ι × Δ, b (θ.2 • p.1) θ.1 • θ.2⁻¹ • a θ.1 + p.2 • c
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, smul_add, map_add, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
    abel

/-- The value of `symbolHom`. -/
@[simp]
theorem symbolHom_apply (b : E →+ ι → ZMod ℓ) (a : ι → V) (c : V) (p : E × ℤ) :
    symbolHom Δ b a c p = ∑ θ : ι × Δ, b (θ.2 • p.1) θ.1 • θ.2⁻¹ • a θ.1 + p.2 • c := by
  simp [symbolHom]

omit [Module (ZMod ℓ) V] [Fintype Δ] [Fintype ι] in
variable (Δ E V) in
/-- The `Δ`-equivariant additive maps `E × ℤ → V`, `Δ` acting trivially on `ℤ`. -/
def equivariantHoms : AddSubgroup (E × ℤ →+ V) where
  carrier := {x | ∀ (δ : Δ) (y : E) (k : ℤ), x (δ • y, k) = δ • x (y, k)}
  add_mem' hx hx' δ y k := by simp [hx δ y k, hx' δ y k, smul_add]
  zero_mem' := by simp
  neg_mem' hx δ y k := by simp [hx δ y k]

omit [Module (ZMod ℓ) V] [Fintype Δ] [Fintype ι] in
/-- Membership in `equivariantHoms`. -/
@[simp]
theorem mem_equivariantHoms_iff {x : E × ℤ →+ V} :
    x ∈ equivariantHoms Δ E V ↔ ∀ (δ : Δ) (y : E) (k : ℤ), x (δ • y, k) = δ • x (y, k) :=
  Iff.rfl

/-- The map `symbolHom` is equivariant when `c` is fixed. -/
theorem symbolHom_mem_equivariantHoms (b : E →+ ι → ZMod ℓ) (a : ι → V) {c : V}
    (hc : ∀ δ : Δ, δ • c = c) : symbolHom Δ b a c ∈ equivariantHoms Δ E V := by
  refine mem_equivariantHoms_iff.2 fun δ y k ↦ ?_
  simp only [symbolHom_apply, smul_add, Finset.smul_sum,
    fun (r : ZMod ℓ) (a : V) ↦ smul_comm δ r a, ← mul_smul,
    smul_comm δ k c, hc]
  congr 1
  -- reindex the sum by `(i, ε) ↦ (i, ε * δ)`
  exact Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl ι) (Equiv.mulRight δ)) _ _
    fun θ ↦ by simp [mul_inv_rev]

/-- **The symbol map**: `(a, c) ↦ symbolHom Δ b a c`, for `c` in a subgroup `K` of fixed
vectors. -/
def symbolsToEquivariantHoms (b : E →+ ι → ZMod ℓ) (K : AddSubgroup V)
    (hK : ∀ c ∈ K, ∀ δ : Δ, δ • c = c) :
    (ι → V) × K →+ equivariantHoms Δ E V where
  toFun p := ⟨symbolHom Δ b p.1 p.2, symbolHom_mem_equivariantHoms b p.1 (hK _ p.2.property)⟩
  map_zero' := by ext p; simp
  map_add' p q := by
    ext y
    simp [smul_add, Finset.sum_add_distrib]
    abel

/-- The map underlying the value of `symbolsToEquivariantHoms`. -/
@[simp]
theorem coe_symbolsToEquivariantHoms_apply (b : E →+ ι → ZMod ℓ) (K : AddSubgroup V)
    (hK : ∀ c ∈ K, ∀ δ : Δ, δ • c = c) (p : (ι → V) × K) :
    (symbolsToEquivariantHoms b K hK p : E × ℤ →+ V) = symbolHom Δ b p.1 p.2 := by
  simp [symbolsToEquivariantHoms]

/-- The kernel of the symbol map: `(a, c)` is in it exactly when `c = 0` and `a` satisfies the
relations `∑ (i, δ), b (δ • y) i • δ⁻¹ • a i = 0` for all `y : E`. -/
theorem mem_ker_symbolsToEquivariantHoms_iff {b : E →+ ι → ZMod ℓ} {K : AddSubgroup V}
    {hK : ∀ c ∈ K, ∀ δ : Δ, δ • c = c} {p : (ι → V) × K} :
    p ∈ (symbolsToEquivariantHoms b K hK).ker ↔
      p.2 = 0 ∧ ∀ y : E, ∑ θ : ι × Δ, b (θ.2 • y) θ.1 • θ.2⁻¹ • p.1 θ.1 = 0 := by
  rw [AddMonoidHom.mem_ker, Subtype.ext_iff, coe_symbolsToEquivariantHoms_apply,
    ZeroMemClass.coe_zero, DFunLike.ext_iff]
  refine ⟨fun h ↦ ⟨Subtype.ext (by simpa using h (0, 1)), fun y ↦ by simpa using h (y, 0)⟩,
    fun ⟨hc, h⟩ q ↦ by simp [hc, h]⟩

/-- **Every equivariant map is given by symbols.** Let `ℓ` be prime, `τ` a Higman trace for `V`
(`∑ δ, δ • τ (δ⁻¹ • a) = a`), and `K` a subgroup of fixed vectors containing all fixed vectors.
If every equivariant `x : E × ℤ →+ V` kills `(y, 0)` whenever all symbols of the translates of
`y` vanish, then `symbolsToEquivariantHoms` is onto. -/
theorem symbolsToEquivariantHoms_surjective [Fact ℓ.Prime] (b : E →+ ι → ZMod ℓ) (K : AddSubgroup V)
    (hK : ∀ c ∈ K, ∀ δ : Δ, δ • c = c) (hK' : ∀ c : V, (∀ δ : Δ, δ • c = c) → c ∈ K)
    (τ : V →+ V) (hτ : ∀ a : V, ∑ δ : Δ, δ • τ (δ⁻¹ • a) = a)
    (hkill : ∀ x ∈ equivariantHoms Δ E V, ∀ y : E, shiftedSymbols Δ b y = 0 → x (y, 0) = 0) :
    Function.Surjective (symbolsToEquivariantHoms b K hK) := by
  classical
  rintro ⟨x, hx⟩
  obtain ⟨v, hv⟩ := (shiftedSymbols Δ b).exists_linearMap_comp_eq_of_ker_le (p := ℓ)
    (x.comp (AddMonoidHom.inl E ℤ)) (hkill x hx)
  rw [mem_equivariantHoms_iff] at hx
  -- the value of `τ ∘ v` at the basis vector of `θ`
  set T : ι × Δ → V := fun θ ↦ τ (v (Pi.single θ 1))
  have hc : x (0, 1) ∈ K := hK' _ fun δ ↦ by simpa using (hx δ 0 1).symm
  refine ⟨(fun i ↦ ∑ δ : Δ, δ • T (i, δ), ⟨x (0, 1), hc⟩), Subtype.ext ?_⟩
  refine AddMonoidHom.ext fun ⟨y, k⟩ ↦ ?_
  have hsplit : x (y, k) = x (y, 0) + k • x (0, 1) := by
    rw [← map_zsmul, ← map_add]
    congr 1
    ext <;> simp
  -- expand `x (w, 0)` in the coordinates of the symbols
  have hexp (w : E) : x (w, 0) = ∑ θ : ι × Δ, b (θ.2 • w) θ.1 • v (Pi.single θ 1) := by
    have := hv w
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.inl_apply] at this
    rw [← this, pi_eq_sum_univ' (shiftedSymbols Δ b w), map_sum]
    simp
  -- average with the trace
  have hx0 : x (y, 0) = ∑ δ : Δ, ∑ θ : ι × Δ, b ((θ.2 * δ⁻¹) • y) θ.1 • δ • T θ := by
    conv_lhs => rw [← hτ (x (y, 0))]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [← hx, hexp, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [ZMod.map_smul, smul_comm δ (_ : ZMod ℓ) _, mul_smul]
  rw [coe_symbolsToEquivariantHoms_apply, symbolHom_apply, hsplit, hx0]
  congr 1
  simp only [Finset.smul_sum, ← mul_smul]
  rw [← Finset.sum_product', ← Finset.sum_product']
  -- reindex by `((i, ε), δ) ↦ (ε⁻¹ * δ, (i, δ))`
  refine Fintype.sum_equiv
    { toFun q := (q.1.2⁻¹ * q.2, (q.1.1, q.2))
      invFun q := ((q.2.1, q.2.2 * q.1⁻¹), q.2.2)
      left_inv q := by simp
      right_inv q := by simp } _ _ fun q ↦ ?_
  simp

omit [Fintype Δ] [Fintype ι] in
/-- **Maps killed by an eigenvalue condition.** Let `ℓ` kill `V`, let `a ↦ z • a - n • a` be
injective on `V`, and suppose that `z • y - n • y ∈ ℓ • E` whenever all symbols of the translates
of `y` vanish. Then every equivariant `x : E →+ V` kills such `y`. -/
theorem apply_eq_zero_of_map_smul_of_shiftedSymbols_eq_zero (b : E →+ ι → ZMod ℓ) {z : Δ} {n : ℕ}
    (hinj : ∀ a : V, z • a - n • a = 0 → a = 0)
    (hzy : ∀ y : E, shiftedSymbols Δ b y = 0 → ∃ c : E, z • y - n • y = ℓ • c)
    {x : E →+ V} (hx : ∀ (δ : Δ) (y : E), x (δ • y) = δ • x y) {y : E}
    (hy : shiftedSymbols Δ b y = 0) : x y = 0 := by
  obtain ⟨c, hc⟩ := hzy y hy
  refine hinj _ ?_
  rw [← hx, ← map_nsmul, ← map_sub, hc, map_nsmul]
  exact ZModModule.char_nsmul_eq_zero ℓ _

omit [Fintype Δ] [Fintype ι] in
/-- **Equivariant maps on `E × ℤ` killed by an eigenvalue condition**: the form of
`apply_eq_zero_of_map_smul_of_shiftedSymbols_eq_zero` for `x : E × ℤ →+ V` and `(y, 0)`. -/
theorem apply_eq_zero_of_mem_equivariantHoms_of_shiftedSymbols_eq_zero (b : E →+ ι → ZMod ℓ)
    {z : Δ} {n : ℕ} (hinj : ∀ a : V, z • a - n • a = 0 → a = 0)
    (hzy : ∀ y : E, shiftedSymbols Δ b y = 0 → ∃ c : E, z • y - n • y = ℓ • c)
    {x : E × ℤ →+ V} (hx : x ∈ equivariantHoms Δ E V) {y : E} (hy : shiftedSymbols Δ b y = 0) :
    x (y, 0) = 0 :=
  apply_eq_zero_of_map_smul_of_shiftedSymbols_eq_zero (x := x.comp (AddMonoidHom.inl E ℤ)) b hinj
    hzy (fun δ y ↦ by simpa using mem_equivariantHoms_iff.1 hx δ y 0) hy

omit [Fintype Δ] [Fintype ι] in
/-- **Equivariant maps kill torsion.** Let `ℓ` kill `V`, let `a ↦ z • a - n • a` be injective on
`V`, and suppose that `z` acts on each torsion element of `E` as a natural number congruent to `n`
modulo `ℓ`. Then every equivariant `x : E →+ V` kills the torsion of `E`. -/
theorem apply_eq_zero_of_map_smul_of_isOfFinAddOrder {z : Δ} {n : ℕ}
    (hinj : ∀ a : V, z • a - n • a = 0 → a = 0)
    (htors : ∀ y : E, IsOfFinAddOrder y → ∃ m : ℕ, (m : ZMod ℓ) = n ∧ z • y = m • y)
    {x : E →+ V} (hx : ∀ (δ : Δ) (y : E), x (δ • y) = δ • x y) {y : E} (hy : IsOfFinAddOrder y) :
    x y = 0 := by
  obtain ⟨m, hm, hzy⟩ := htors y hy
  refine hinj _ ?_
  rw [← hx, hzy, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod ℓ), hm, Nat.cast_smul_eq_nsmul,
    sub_self]

omit [Fintype Δ] [Fintype ι] in
/-- **Equivariant maps on `E × ℤ` kill torsion**: the form of
`apply_eq_zero_of_map_smul_of_isOfFinAddOrder` for `x : E × ℤ →+ V`. -/
theorem apply_eq_zero_of_mem_equivariantHoms_of_isOfFinAddOrder {z : Δ} {n : ℕ}
    (hinj : ∀ a : V, z • a - n • a = 0 → a = 0)
    (htors : ∀ y : E, IsOfFinAddOrder y → ∃ m : ℕ, (m : ZMod ℓ) = n ∧ z • y = m • y)
    {x : E × ℤ →+ V} (hx : x ∈ equivariantHoms Δ E V) {p : E × ℤ} (hp : IsOfFinAddOrder p) :
    x p = 0 := by
  obtain ⟨y, k⟩ := p
  have hk : k = 0 := hp.snd.eq_zero'
  subst hk
  exact apply_eq_zero_of_map_smul_of_isOfFinAddOrder (x := x.comp (AddMonoidHom.inl E ℤ)) hinj
    htors (fun δ y ↦ by simpa using mem_equivariantHoms_iff.1 hx δ y 0) hp.fst

open scoped MonoidAlgebra in
/-- **Equivariant maps killing torsion, by Dirichlet-type data.** Let `V` be a finite
`R[Δ]`-module, the group elements acting as in the given action, Higman-projective and killed
by a prime `ℓ`. Let `Z` be a finite `Δ`-set and `E` a finitely generated `Δ`-module with
`finrank (E × ℤ) ≤ #Z`, and suppose that `E × ℤ` carries linearly independent additive forms
`Λ z`, for `z ∈ Z`, with values in a domain of characteristic zero, permuted by `Δ` as `Z` is
(`Δ` acting trivially on `ℤ`). Then the equivariant maps `E × ℤ → V` killing torsion are as many
as the equivariant maps `Z → V`. -/
theorem natCard_equivariantHoms_torsion_le_ker_eq_natCard_equivariant
    {R : Type*} [Semiring R] [Module R[Δ] V]
    (hR : ∀ (δ : Δ) (a : V), MonoidAlgebra.of R Δ δ • a = δ • a) {ℓ : ℕ} [Fact ℓ.Prime]
    [Finite V] (hℓ : ∀ a : V, ℓ • a = 0) (hV : IsHigmanProjective R Δ V)
    {Z : Type*} [Fintype Z] [MulAction Δ Z] [Module.Finite ℤ E]
    (hE : Module.finrank ℤ (E × ℤ) ≤ Fintype.card Z) {K : Type*} [CommRing K] [IsDomain K]
    [CharZero K] (Λ : Z → E × ℤ →+ K) (hΛ : LinearIndependent K fun z ↦ ⇑(Λ z))
    (hΛg : ∀ (δ : Δ) z (y : E) (k : ℤ), Λ (δ • z) (δ • y, k) = Λ z (y, k)) :
    Nat.card {x : equivariantHoms Δ E V // ∀ p, IsOfFinAddOrder p → x.val p = 0} =
      Nat.card {f : Z → V // ∀ (δ : Δ) z, f (δ • z) = δ • f z} := by
  -- `Δ` acts on `ℤ` trivially, through the trivial map to the multiplicative monoid of `ℤ`
  let : DistribMulAction Δ ℤ := DistribMulAction.compHom ℤ (1 : Δ →* ℤ)
  have hsmulℤ (δ : Δ) (k : ℤ) : δ • k = k := by
    -- the action of `δ` is multiplication by `1`
    exact (MulAction.compHom_smul_def (1 : Δ →* ℤ) δ k).trans (by simp)
  have hsmul (δ : Δ) (p : E × ℤ) : δ • p = (δ • p.1, p.2) := by rw [Prod.smul_def, hsmulℤ]
  have hZ : Nat.card {f : Z → V // ∀ (δ : Δ) z, f (δ • z) = δ • f z} =
      Nat.card {f : Z → V // ∀ (δ : Δ) z, f (δ • z) = MonoidAlgebra.of R Δ δ • f z} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun f ↦ by simp only [hR])
  rw [hZ, ← hV.natCard_equivariant_addMonoidHom_torsion_le_ker_eq_natCard_equivariant hℓ hE Λ hΛ
    fun δ z p ↦ by rw [hsmul]; exact hΛg δ z p.1 p.2]
  refine Nat.card_congr
    { toFun x := ⟨x.val.val, fun δ p ↦ by
        rw [hsmul, hR]
        exact mem_equivariantHoms_iff.1 x.val.property δ p.1 p.2, x.property⟩
      invFun f := ⟨⟨f.val, mem_equivariantHoms_iff.2 fun δ y k ↦ by
        rw [← hR, ← f.property.1 δ (y, k), hsmul]⟩, f.property.2⟩
      -- both maps keep the underlying additive map
      left_inv x := rfl
      right_inv f := rfl }

end TauCeti
