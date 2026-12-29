/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import TauCeti.Algebra.DirectSum.Laurent
public import TauCeti.RepresentationTheory.KLR.BaseChange
public import TauCeti.RepresentationTheory.KLR.Grading
public import TauCeti.RepresentationTheory.KLR.Rescale.Basic

/-!
# Grading quiver Hecke algebras over a graded coefficient ring

Let the coefficient ring `B` be graded by `𝓑 : ℤ → σ`. The parameters are *homogeneous over*
`𝓑` (`TauCeti.KLR.Parameters.IsHomogeneousOver`) when every leading unit `tᵢⱼ` has degree `0`
and the coefficient `sᵢⱼ^(pq)` of `u^p v^q` in `Qᵢⱼ` has degree `2(dᵢ(-aᵢⱼ) - p dᵢ - q dⱼ)`.
Then every defining relation is homogeneous for the total degree: a dot on a strand of colour
`i` has degree `2dᵢ`, a crossing of colours `i`, `j` has degree `-(αᵢ, αⱼ)`, and a scalar of
`𝓑 a` has degree `a`. When `B` sits in degree `0`, the condition says that the parameters are
homogeneous (`TauCeti.KLR.Parameters.isHomogeneousOver_iff_isHomogeneous`), and the pieces are
those of `TauCeti.KLR.QuiverHeckeAlgebra.gradedPiece`
(`TauCeti.KLR.QuiverHeckeAlgebra.toAddSubgroup_gradedPiece`). A graded base allows lower terms
of `Qᵢⱼ` of smaller weight, as for the universal ring of filtered parameters graded by the
missing degrees of its lower coefficients (Kang–Kashiwara (3.1)).

The piece `totalGradedPiece P 𝓑 n d` is the additive span of the elements `b • w` with `b`
homogeneous in `B` and `w` a word in coloured generators, of total degree `d`. Over homogeneous
parameters these pieces form a `GradedRing` (`isInternal_totalGradedPiece`), in which `B`
acts by a graded action: `𝓑 a` maps the piece of degree `d` into that of degree `a + d`.

The decomposition is detected by a coaction rather than by checking the relations again. Over
the Laurent polynomial ring `B[T, T⁻¹]`, the homogeneous coaction `b ↦ ∑ₐ bₐ Tᵃ` of `B`
changes the parameters into the rescaling of the constant ones by the dot scales `T^(2dᵢ)` and
the crossing scales `T^(dᵢ(-aᵢⱼ))`. Composing coefficient change with the rescaling isomorphism
(`TauCeti.KLR.QuiverHeckeAlgebra.rescaleAlgHom`) gives a ring homomorphism
`degreeCoaction : R_B(P) → R_(B[T,T⁻¹])(P)` that multiplies an element of degree `d` by `Tᵈ`.
By base change (`TauCeti.KLR.QuiverHeckeAlgebra.baseChangeAlgEquiv`) its target is
`B[T, T⁻¹] ⊗_B R_B(P)`, free over `R_B(P)` on the powers of `T`, so the components of distinct
degrees are independent.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §3, (3.1), for quiver Hecke algebras over a graded
  commutative base ring.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2, for the degrees of the
  generators.
-/

public section

noncomputable section

open LaurentPolynomial
open scoped LaurentPolynomial TensorProduct

namespace TauCeti.KLR

variable {I : Type*} {A : SymmetrizableDatum I} {B σ : Type*} [CommRing B] [SetLike σ B]

namespace Parameters

variable (A B) in
/-- The dot scales `T^(2dᵢ)` of the degree coaction. -/
def degreeDotScale (i : I) : (B[T;T⁻¹])ˣ :=
  unitOfInvertible (T (2 * A.symmetrizer i : ℤ))

variable (A B) in
/-- The distinct-colour crossing scales `T^(dᵢ(-aᵢⱼ))` of the degree coaction. -/
def degreeCrossingScale (i j : I) (_ : i ≠ j) : (B[T;T⁻¹])ˣ :=
  unitOfInvertible (T (A.symmetrizer i * edgeDegree A i j : ℕ))

@[simp]
theorem val_degreeDotScale (i : I) :
    (degreeDotScale A B i : B[T;T⁻¹]) = T (2 * A.symmetrizer i : ℤ) := (rfl)

@[simp]
theorem val_inv_degreeDotScale (i : I) :
    ((degreeDotScale A B i)⁻¹ : (B[T;T⁻¹])ˣ) = (T (-(2 * A.symmetrizer i : ℤ)) : B[T;T⁻¹]) := by
  rw [degreeDotScale, val_inv_unitOfInvertible, invOf_T]

@[simp]
theorem val_degreeCrossingScale (i j : I) (h : i ≠ j) :
    (degreeCrossingScale A B i j h : B[T;T⁻¹]) = T (A.symmetrizer i * edgeDegree A i j : ℕ) :=
  (rfl)

variable {P : Parameters A B} {𝓑 : ℤ → σ} [AddSubmonoidClass σ B] [GradedRing 𝓑]

/-- **The degree coaction rescales the parameters.** Applying the homogeneous coaction
`b ↦ ∑ₐ bₐ Tᵃ` of `B` to parameters homogeneous over `𝓑` gives the rescaling of the constant
parameters over `B[T, T⁻¹]` by the dot scales `T^(2dᵢ)` and the crossing scales `T^(dᵢ(-aᵢⱼ))`. -/
theorem IsHomogeneousOver.rescale_map_algebraMap_eq_map (hP : P.IsHomogeneousOver 𝓑) :
    (P.map (algebraMap B B[T;T⁻¹])).rescale (degreeDotScale A B) (degreeCrossingScale A B) =
      P.map (decomposeLaurentRingHom 𝓑) := by
  refine Parameters.ext (funext fun i => funext fun j => funext fun h => Units.ext ?_)
    (funext fun i => funext fun j => funext fun h => funext fun p => funext fun q => ?_)
  -- Collect the monomials `T` of each rescaled coefficient into a single monomial.
  all_goals
    simp only [rescale_t, rescale_s, map_t, map_s, Units.val_mul, Units.val_pow_eq_pow_val,
      val_inv_degreeDotScale, val_degreeCrossingScale, Units.coe_map, RingHom.coe_toMonoidHom,
      ← C_eq_algebraMap, coe_decomposeLaurentRingHom, decomposeLaurent_of_mem 𝓑 (hP.t_mem _ _ _),
      decomposeLaurent_of_mem 𝓑 (hP.s_mem _ _ _ _ _), T_pow, mul_right_comm _ (C _), ← T_add]
    rw [mul_comm, symmetrizer_mul_edgeDegree A j i]
    congr 2
    push_cast
    ring

end Parameters

namespace QuiverHeckeAlgebra

open Parameters

variable [Fintype I] [DecidableEq I] {P : Parameters A B} {𝓑 : ℤ → σ} {n : ℕ}

/-! ### The homogeneous pieces -/

section Pieces

variable (P 𝓑 n) in
/-- The piece of total degree `d`: the additive span of the products `b • w` of a homogeneous
coefficient `b ∈ 𝓑 a` with a word `w` in coloured generators of degree `d - a`. For parameters
homogeneous over `𝓑` these pieces grade the quiver Hecke algebra
(`TauCeti.KLR.QuiverHeckeAlgebra.isInternal_totalGradedPiece`). -/
def totalGradedPiece (d : ℤ) : AddSubgroup (QuiverHeckeAlgebra P n) :=
  AddSubgroup.closure {x | ∃ a, ∃ b ∈ 𝓑 a, ∃ l : List (Generator I n × (Fin n → I)),
    a + (l.map (generatorDegree A n)).sum = d ∧ b • (l.map (coloredGenerator P)).prod = x}

variable (P 𝓑 n) in
/-- A total-degree piece is the additive span of the homogeneous coefficients times words in
coloured generators of that total degree. -/
theorem totalGradedPiece_def (d : ℤ) :
    totalGradedPiece P 𝓑 n d =
      AddSubgroup.closure {x | ∃ a, ∃ b ∈ 𝓑 a, ∃ l : List (Generator I n × (Fin n → I)),
        a + (l.map (generatorDegree A n)).sum = d ∧ b • (l.map (coloredGenerator P)).prod = x} :=
  (rfl)

/-- A total-degree piece lies in an additive subgroup exactly when every homogeneous coefficient
times a word in coloured generators of that total degree does. -/
theorem totalGradedPiece_le_iff (d : ℤ) (H : AddSubgroup (QuiverHeckeAlgebra P n)) :
    totalGradedPiece P 𝓑 n d ≤ H ↔
      ∀ a, ∀ b ∈ 𝓑 a, ∀ l : List (Generator I n × (Fin n → I)),
        a + (l.map (generatorDegree A n)).sum = d → b • (l.map (coloredGenerator P)).prod ∈ H := by
  rw [totalGradedPiece_def, AddSubgroup.closure_le]
  exact ⟨fun h a b hb l hl => h ⟨a, b, hb, l, hl, rfl⟩,
    fun h _ ⟨a, b, hb, l, hl, hx⟩ => hx ▸ h a b hb l hl⟩

/-- A homogeneous coefficient times a word in coloured generators lies in the piece of its total
degree. -/
theorem smul_prod_mem_totalGradedPiece {a d : ℤ} {b : B} (hb : b ∈ 𝓑 a)
    {l : List (Generator I n × (Fin n → I))} (hl : a + (l.map (generatorDegree A n)).sum = d) :
    b • (l.map (coloredGenerator P)).prod ∈ totalGradedPiece P 𝓑 n d :=
  AddSubgroup.subset_closure ⟨a, b, hb, l, hl, rfl⟩

/-- Multiplication by a coefficient of degree `a` raises the total degree by `a`. -/
theorem smul_mem_totalGradedPiece [SetLike.GradedMul 𝓑] {a d : ℤ} {b : B} (hb : b ∈ 𝓑 a)
    {x : QuiverHeckeAlgebra P n} (hx : x ∈ totalGradedPiece P 𝓑 n d) :
    b • x ∈ totalGradedPiece P 𝓑 n (a + d) := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨c, b', hb', l, hl, rfl⟩ := hx
    rw [smul_smul]
    exact smul_prod_mem_totalGradedPiece (SetLike.GradedMul.mul_mem hb hb')
      (by rw [← hl, add_assoc])
  | zero => simp
  | add x y _ _ hx hy => simpa only [smul_add] using add_mem hx hy
  | neg x _ hx => simpa only [smul_neg] using neg_mem hx

/-- The coefficient ring acts on the total-degree pieces by a graded action. -/
instance [SetLike.GradedMul 𝓑] : SetLike.GradedSMul 𝓑 (totalGradedPiece P 𝓑 n) :=
  ⟨fun _ _ _ _ hb hx => smul_mem_totalGradedPiece hb hx⟩

/-- The total-degree pieces are closed under multiplication and contain `1` in degree `0`. -/
instance [SetLike.GradedMonoid 𝓑] : SetLike.GradedMonoid (totalGradedPiece P 𝓑 n) where
  one_mem := by
    simpa using smul_prod_mem_totalGradedPiece (P := P) (n := n) (SetLike.one_mem_graded 𝓑)
      (l := []) (by simp)
  mul_mem {c d x y} hx hy := by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      induction hy using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨a, b, hb, l, hl, rfl⟩ := hx
        obtain ⟨a', b', hb', l', hl', rfl⟩ := hy
        rw [smul_mul_smul_comm, ← List.prod_append, ← List.map_append]
        refine smul_prod_mem_totalGradedPiece (SetLike.GradedMul.mul_mem hb hb') ?_
        rw [List.map_append, List.sum_append, ← hl, ← hl']
        abel
      | zero => simp
      | add y z _ _ hy hz => simpa only [mul_add] using add_mem hy hz
      | neg y _ hy => simpa only [mul_neg] using neg_mem hy
    | zero => simp
    | add x z _ _ hx hz => simpa only [add_mul] using add_mem hx hz
    | neg x _ hx => simpa only [neg_mul] using neg_mem hx

/-- A coefficient of degree `a` lies in the piece of degree `a`. -/
theorem algebraMap_mem_totalGradedPiece {a : ℤ} {b : B} (hb : b ∈ 𝓑 a) :
    algebraMap B (QuiverHeckeAlgebra P n) b ∈ totalGradedPiece P 𝓑 n a := by
  simpa [Algebra.algebraMap_eq_smul_one] using
    smul_prod_mem_totalGradedPiece (P := P) (n := n) hb (l := []) (by simp)

variable (P 𝓑 n) in
/-- Over a coefficient ring concentrated in degree `0`, the total-degree pieces are the
homogeneous pieces `TauCeti.KLR.QuiverHeckeAlgebra.gradedPiece`. -/
theorem toAddSubgroup_gradedPiece (h𝓑 : ∀ a (b : B), b ∈ 𝓑 a ↔ a = 0 ∨ b = 0) (d : ℤ) :
    (gradedPiece P n d).toAddSubgroup = totalGradedPiece P 𝓑 n d := by
  refine le_antisymm (fun x hx => ?_) ((AddSubgroup.closure_le _).mpr ?_)
  · rw [Submodule.mem_toAddSubgroup, gradedPiece_def, TauCeti.GradedAlgebra.wordSpan_def] at hx
    induction hx using Submodule.closure_induction with
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul_mem c x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      exact smul_prod_mem_totalGradedPiece ((h𝓑 0 c).mpr (.inl rfl)) (by rw [hl, zero_add])
  · rintro _ ⟨a, b, hb, l, hl, rfl⟩
    rcases (h𝓑 a b).mp hb with rfl | rfl
    · exact Submodule.smul_mem _ b (word_mem_gradedPiece P (by rw [← hl, zero_add]))
    · rw [zero_smul]
      exact zero_mem _

variable [SetLike.GradedOne 𝓑]

/-- A coloured generator lies in the piece of its degree. -/
theorem coloredGenerator_mem_totalGradedPiece (s : Generator I n × (Fin n → I)) :
    coloredGenerator P s ∈ totalGradedPiece P 𝓑 n (generatorDegree A n s) := by
  simpa using smul_prod_mem_totalGradedPiece (P := P) (n := n) (SetLike.one_mem_graded 𝓑)
    (l := [s]) (by simp)

/-- Sequence idempotents have total degree `0`. -/
theorem e_mem_totalGradedPiece (i : Fin n → I) : e (P := P) i ∈ totalGradedPiece P 𝓑 n 0 := by
  simpa using coloredGenerator_mem_totalGradedPiece (P := P) (𝓑 := 𝓑) (.idempotent i, i)

/-- The dot `y_r e(i)` has total degree `2d_(iᵣ)`. -/
theorem y_mul_e_mem_totalGradedPiece (r : Fin n) (i : Fin n → I) :
    y (P := P) r * e i ∈ totalGradedPiece P 𝓑 n (2 * A.symmetrizer (i r)) := by
  simpa using coloredGenerator_mem_totalGradedPiece (P := P) (𝓑 := 𝓑) (.dot r, i)

/-- The crossing `ψ_r e(i)` has total degree `-(α_(iᵣ), α_(iᵣ₊₁))`. -/
theorem psi_mul_e_mem_totalGradedPiece (r : Fin (n - 1)) (i : Fin n → I) :
    psi (P := P) r * e i ∈
      totalGradedPiece P 𝓑 n (A.crossingDegree (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩)) := by
  simpa using coloredGenerator_mem_totalGradedPiece (P := P) (𝓑 := 𝓑) (.crossing r, i)

/-- A power of a coloured dot has total degree `m • 2d_(iᵣ)`, including exponent zero, where it
is the sequence idempotent. -/
theorem y_pow_mul_e_mem_totalGradedPiece (r : Fin n) (i : Fin n → I) (m : ℕ) :
    y (P := P) r ^ m * e i ∈ totalGradedPiece P 𝓑 n (m • (2 * A.symmetrizer (i r) : ℤ)) := by
  cases m with
  | zero => simpa using e_mem_totalGradedPiece (P := P) (𝓑 := 𝓑) i
  | succ m =>
    -- The power is the word repeating the coloured dot `m + 1` times.
    simpa [(commute_y_e r i).mul_pow, (isIdempotentElem_e P n i).pow_succ_eq,
      List.map_replicate, List.prod_replicate, List.sum_replicate] using
      smul_prod_mem_totalGradedPiece (P := P) (n := n) (SetLike.one_mem_graded 𝓑)
        (l := List.replicate (m + 1) (.dot r, i)) rfl

end Pieces

/-! ### Graded coefficient change -/

section CoefficientChange

variable {C τ : Type*} [CommRing C] [SetLike τ C] {P' : Parameters A C} {𝒞 : ℤ → τ}

/-- Coefficient change fixes coloured generators. -/
@[simp]
theorem map_coloredGenerator (f : B →+* C) (hP : P.map f = P')
    (s : Generator I n × (Fin n → I)) :
    map f hP (coloredGenerator P s) = coloredGenerator P' s := by
  rcases s with ⟨g, i⟩
  cases g <;> simp only [coloredGenerator_idempotent, coloredGenerator_dot,
    coloredGenerator_crossing, map_mul, map_e, map_y, map_psi]

/-- A degree-preserving coefficient change preserves the total degrees of quiver Hecke
algebra elements. Neither parameter homogeneity nor a decomposition is needed for this bound. -/
theorem map_mem_totalGradedPiece (f : B →+* C) (hP : P.map f = P')
    (hf : ∀ a, ∀ b ∈ 𝓑 a, f b ∈ 𝒞 a) {d : ℤ} {x : QuiverHeckeAlgebra P n}
    (hx : x ∈ totalGradedPiece P 𝓑 n d) :
    map f hP x ∈ totalGradedPiece P' 𝒞 n d :=
  (totalGradedPiece_le_iff d ((totalGradedPiece P' 𝒞 n d).comap (map f hP).toAddMonoidHom)).mpr
    (fun a b hb l hl => by
      simpa only [AddSubgroup.mem_comap, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
        map_smul, _root_.map_list_prod, List.map_map, Function.comp_def,
        map_coloredGenerator] using smul_prod_mem_totalGradedPiece (P := P') (hf a b hb) hl) hx

/-- Graded coefficient change on the total gradings of quiver Hecke algebras. -/
def mapTotalGradedRingHom (f : B →+* C) (hP : P.map f = P')
    (hf : ∀ a, ∀ b ∈ 𝓑 a, f b ∈ 𝒞 a) :
    totalGradedPiece P 𝓑 n →+*ᵍ totalGradedPiece P' 𝒞 n where
  __ := map f hP
  map_mem := map_mem_totalGradedPiece f hP hf

@[simp]
theorem mapTotalGradedRingHom_toRingHom (f : B →+* C) (hP : P.map f = P')
    (hf : ∀ a, ∀ b ∈ 𝓑 a, f b ∈ 𝒞 a) :
    (mapTotalGradedRingHom (n := n) f hP hf).toRingHom = map f hP := (rfl)

@[simp]
theorem mapTotalGradedRingHom_apply (f : B →+* C) (hP : P.map f = P')
    (hf : ∀ a, ∀ b ∈ 𝓑 a, f b ∈ 𝒞 a) (x : QuiverHeckeAlgebra P n) :
    mapTotalGradedRingHom f hP hf x = map f hP x := (rfl)

end CoefficientChange

/-! ### The degree coaction -/

/-- Rescaling by the Laurent units of the generator degrees multiplies a coloured
generator by the Laurent monomial of its degree. -/
theorem rescaleAlgHom_degreeScale_coloredGenerator {Q : Parameters A B[T;T⁻¹]}
    (hQ : (P.map (algebraMap B B[T;T⁻¹])).rescale (degreeDotScale A B)
      (degreeCrossingScale A B) = Q) (s : Generator I n × (Fin n → I)) :
    rescaleAlgHom _ _ hQ (coloredGenerator Q s) =
      (T (generatorDegree A n s) : B[T;T⁻¹]) •
        coloredGenerator (P.map (algebraMap B B[T;T⁻¹])) s := by
  obtain ⟨g, i⟩ := s
  cases g with
  | idempotent j =>
    simp only [coloredGenerator_idempotent, map_mul, rescaleAlgHom_e,
      generatorDegree_idempotent, T_zero, one_smul]
  | dot r =>
    simp only [coloredGenerator_dot, rescaleAlgHom_y_mul_e, generatorDegree_dot, val_degreeDotScale]
  | crossing r =>
    simp only [coloredGenerator_crossing, rescaleAlgHom_psi_mul_e, generatorDegree_crossing]
    congr 1
    by_cases h : i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩
    · rw [h, crossingScale_self, val_inv_degreeDotScale, SymmetrizableDatum.crossingDegree_self,
        neg_mul]
    · rw [crossingScale_of_ne _ _ h, val_degreeCrossingScale,
        crossingDegree_eq_symmetrizer_mul_edgeDegree A h]

section Coaction

variable [AddSubmonoidClass σ B] [GradedRing 𝓑]

variable (n) in
/-- The **degree coaction** `R_B(P) → R_(B[T,T⁻¹])(P)`: coefficient change along the homogeneous
coaction `b ↦ ∑ₐ bₐ Tᵃ` of `B`, followed by the rescaling isomorphism with dot scales `T^(2dᵢ)`
and crossing scales `T^(dᵢ(-aᵢⱼ))`. It multiplies every element of total degree `d` by `Tᵈ`
(`TauCeti.KLR.QuiverHeckeAlgebra.degreeCoaction_of_mem`). -/
def degreeCoaction (hP : P.IsHomogeneousOver 𝓑) :
    QuiverHeckeAlgebra P n →+* QuiverHeckeAlgebra (P.map (algebraMap B B[T;T⁻¹])) n :=
  (rescaleAlgHom (degreeDotScale A B) (degreeCrossingScale A B)
    hP.rescale_map_algebraMap_eq_map).toRingHom.comp (map (decomposeLaurentRingHom 𝓑) rfl)

variable (hP : P.IsHomogeneousOver 𝓑)

/-- The degree coaction on scalars is the homogeneous coaction of `B`. -/
@[simp]
theorem degreeCoaction_algebraMap (b : B) :
    degreeCoaction n hP (algebraMap B _ b) = algebraMap _ _ (decomposeLaurent 𝓑 b) := by
  simp [degreeCoaction]

/-- The degree coaction multiplies a coloured generator by the power of `T` given by its
degree. -/
theorem degreeCoaction_coloredGenerator (s : Generator I n × (Fin n → I)) :
    degreeCoaction n hP (coloredGenerator P s) =
      (T (generatorDegree A n s) : B[T;T⁻¹]) •
        map (algebraMap B B[T;T⁻¹]) rfl (coloredGenerator P s) := by
  rw [degreeCoaction, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_coloredGenerator, rescaleAlgHom_degreeScale_coloredGenerator, map_coloredGenerator]

/-- The degree coaction multiplies a homogeneous coefficient times a word in coloured
generators by the power of `T` given by its total degree. -/
theorem degreeCoaction_smul_prod {a : ℤ} {b : B} (hb : b ∈ 𝓑 a)
    (l : List (Generator I n × (Fin n → I))) :
    degreeCoaction n hP (b • (l.map (coloredGenerator P)).prod) =
      (T (a + (l.map (generatorDegree A n)).sum) : B[T;T⁻¹]) •
        map (algebraMap B B[T;T⁻¹]) rfl (b • (l.map (coloredGenerator P)).prod) := by
  have hl : degreeCoaction n hP (l.map (coloredGenerator P)).prod =
      (T (l.map (generatorDegree A n)).sum : B[T;T⁻¹]) •
        map (algebraMap B B[T;T⁻¹]) rfl (l.map (coloredGenerator P)).prod := by
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, ih,
        degreeCoaction_coloredGenerator, smul_mul_smul_comm, T_add]
  rw [map_smul, Algebra.smul_def b, map_mul, hl, degreeCoaction_algebraMap,
    decomposeLaurent_of_mem 𝓑 hb, ← Algebra.smul_def, smul_smul, smul_smul, ← C_eq_algebraMap,
    T_add]
  congr 1
  ring

/-- **The degree coaction detects the total degree.** On the piece of total degree `d`, the
degree coaction is multiplication by `Tᵈ` after coefficient extension. -/
theorem degreeCoaction_of_mem {d : ℤ} {x : QuiverHeckeAlgebra P n}
    (hx : x ∈ totalGradedPiece P 𝓑 n d) :
    degreeCoaction n hP x = (T d : B[T;T⁻¹]) • map (algebraMap B B[T;T⁻¹]) rfl x := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, b, hb, l, rfl, rfl⟩ := hx
    exact degreeCoaction_smul_prod hP hb l
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | neg x _ hx => simp [hx]

end Coaction

/-! ### The decomposition -/

section Decomposition

variable [AddSubmonoidClass σ B] [GradedRing 𝓑]

omit [AddSubmonoidClass σ B] [GradedRing 𝓑] in
/-- After extension to `B[T, T⁻¹]`, elements multiplied by distinct powers of `T` are
independent: `B[T, T⁻¹] ⊗_B R_B(P)` is free over `R_B(P)` on the powers of `T`. -/
private theorem eq_zero_of_sum_T_smul_eq_zero (F : ℤ →₀ QuiverHeckeAlgebra P n)
    (hF : (F.sum fun d x => (T d : B[T;T⁻¹]) • map (algebraMap B B[T;T⁻¹]) rfl x) = 0) :
    F = 0 := by
  apply TensorProduct.sum_tmul_basis_left_eq_zero (AddMonoidAlgebra.basis ℤ B)
  apply (baseChangeAlgEquiv (n := n) (P' := P.map (algebraMap B B[T;T⁻¹])) rfl).injective
  rw [map_finsuppSum, map_zero, ← hF]
  refine Finsupp.sum_congr fun d _ => ?_
  rw [baseChangeAlgEquiv_tmul, AddMonoidAlgebra.basis_apply, single_eq_C_mul_T, map_one,
    one_mul]

/-- The total-degree pieces span: every element is a sum of homogeneous ones. -/
private theorem coeRingHom_totalGradedPiece_surjective :
    Function.Surjective (DirectSum.coeRingHom (totalGradedPiece P 𝓑 n)) := by
  classical
  intro x
  have hx : x ∈ Algebra.adjoin B (Set.range (coloredGenerator P)) := by
    rw [adjoin_range_coloredGenerator]
    trivial
  rw [← RingHom.mem_rangeS]
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    exact ⟨DirectSum.of _ _ ⟨_, coloredGenerator_mem_totalGradedPiece s⟩,
      DirectSum.coeRingHom_of _ _ _⟩
  | algebraMap b =>
    rw [← DirectSum.sum_support_decompose 𝓑 b, map_sum]
    exact sum_mem fun a _ => ⟨DirectSum.of _ a
      ⟨_, algebraMap_mem_totalGradedPiece (DirectSum.decompose 𝓑 b a).property⟩,
      DirectSum.coeRingHom_of _ _ _⟩
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The degree coaction determines the homogeneous components: if it maps the sum of a family of
homogeneous elements to `∑_d Tᵈ G_d` after coefficient extension, then each component is
`G_d`. -/
private theorem coe_apply_eq_of_degreeCoaction_eq (hP : P.IsHomogeneousOver 𝓑)
    (f : DirectSum ℤ fun d => totalGradedPiece P 𝓑 n d) (G : ℤ →₀ QuiverHeckeAlgebra P n)
    (hG : degreeCoaction n hP (DirectSum.coeAddMonoidHom _ f) =
      G.sum fun d x => (T d : B[T;T⁻¹]) • map (algebraMap B B[T;T⁻¹]) rfl x) (c : ℤ) :
    (f c : QuiverHeckeAlgebra P n) = G c := by
  classical
  let F : ℤ →₀ QuiverHeckeAlgebra P n :=
    Finsupp.onFinset f.support (fun d => (f d : QuiverHeckeAlgebra P n)) fun d hd => by
      simpa using hd
  have hF : (F.sum fun d x => (T d : B[T;T⁻¹]) • map (algebraMap B B[T;T⁻¹]) rfl x) =
      degreeCoaction n hP (DirectSum.coeAddMonoidHom _ f) := by
    rw [Finsupp.sum_of_support_subset F Finsupp.support_onFinset_subset _ (by simp),
      DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun d _ => by
      rw [Finsupp.onFinset_apply, degreeCoaction_of_mem hP (f d).property]
  have h0 : F - G = 0 := by
    refine eq_zero_of_sum_T_smul_eq_zero _ ?_
    rw [Finsupp.sum_sub_index (by simp [smul_sub]), hF, hG, sub_self]
  simpa [F] using congrArg (· c) (sub_eq_zero.mp h0)

variable (P 𝓑 n) in
/-- **Quiver Hecke algebras over a graded coefficient ring are graded.** For parameters
homogeneous over the grading `𝓑` of `B`, the total-degree pieces form an internal direct sum. -/
theorem isInternal_totalGradedPiece (hP : P.IsHomogeneousOver 𝓑) :
    DirectSum.IsInternal (totalGradedPiece P 𝓑 n) := by
  have hcoe : (DirectSum.coeRingHom (totalGradedPiece P 𝓑 n) : _ →+ _) =
      DirectSum.coeAddMonoidHom (totalGradedPiece P 𝓑 n) :=
    DirectSum.addHom_ext fun d x => by simp
  refine ⟨(injective_iff_map_eq_zero _).mpr fun f hf => ?_, ?_⟩
  · -- Apply the degree coaction and compare coefficients of the powers of `T`.
    ext d
    simpa using coe_apply_eq_of_degreeCoaction_eq hP f 0
      (by rw [hf, map_zero, Finsupp.sum_zero_index]) d
  · rw [← hcoe]
    exact coeRingHom_totalGradedPiece_surjective

/-- For parameters homogeneous over `𝓑`, the total-degree pieces grade the quiver Hecke
algebra. -/
instance instGradedRingTotalGradedPiece [Fact (P.IsHomogeneousOver 𝓑)] :
    GradedRing (totalGradedPiece P 𝓑 n) where
  __ := (isInternal_totalGradedPiece P 𝓑 n Fact.out).chooseDecomposition

/-- **Membership in a total-degree piece is detected by the degree coaction.** An element has
total degree `d` exactly when the degree coaction multiplies it by `Tᵈ`. -/
theorem mem_totalGradedPiece_iff (hP : P.IsHomogeneousOver 𝓑) {d : ℤ}
    {x : QuiverHeckeAlgebra P n} :
    x ∈ totalGradedPiece P 𝓑 n d ↔
      degreeCoaction n hP x = (T d : B[T;T⁻¹]) • map (algebraMap B B[T;T⁻¹]) rfl x := by
  classical
  refine ⟨degreeCoaction_of_mem hP, fun hx => ?_⟩
  have : Fact (P.IsHomogeneousOver 𝓑) := ⟨hP⟩
  have hd := coe_apply_eq_of_degreeCoaction_eq hP (DirectSum.decompose (totalGradedPiece P 𝓑 n) x)
    (Finsupp.single d x) (by
      rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum, DirectSum.sum_support_decompose,
        hx, Finsupp.sum_single_index (by simp)]) d
  rw [Finsupp.single_eq_same] at hd
  exact hd ▸ (DirectSum.decompose (totalGradedPiece P 𝓑 n) x d).property

end Decomposition

end QuiverHeckeAlgebra

end TauCeti.KLR
