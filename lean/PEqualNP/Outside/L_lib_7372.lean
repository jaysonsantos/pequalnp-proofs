import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7372

open Matrix Polynomial

theorem waScaled {B : Type} [CommRing B] (m k : ℕ) (U : Matrix (Fin m) (Fin k) B)
    (V : Matrix (Fin k) (Fin m) B) (c : B) :
    det (c • (1 : Matrix (Fin m) (Fin m) B) + U * V) * c ^ k =
      c ^ m * det (c • (1 : Matrix (Fin k) (Fin k) B) + V * U) := by
  have h1 : fromBlocks (c • (1 : Matrix (Fin m) (Fin m) B)) (-U) V 1 *
      fromBlocks 1 0 0 (c • (1 : Matrix (Fin k) (Fin k) B)) =
      fromBlocks (c • (1 : Matrix (Fin m) (Fin m) B)) 0 0 1 *
      fromBlocks 1 (-U) V (c • (1 : Matrix (Fin k) (Fin k) B)) := by
    simp only [fromBlocks_multiply]
    congr 1 <;> simp [Matrix.mul_smul, Matrix.smul_mul]
  have h2 := congrArg det h1
  rw [det_mul, det_mul] at h2
  simp only [det_fromBlocks_one₂₂, det_fromBlocks_one₁₁, det_fromBlocks_zero₂₁, Matrix.mul_zero,
    sub_zero, det_one, det_smul, Fintype.card_fin, mul_one, one_mul] at h2
  simpa [sub_neg_eq_add, Matrix.neg_mul, Matrix.mul_neg] using h2

theorem blockId {R : Type} [CommRing R] (m : ℕ) (M S : Matrix (Fin m) (Fin m) R)
    (E : Matrix (Fin m) (Fin m) (Polynomial R)) :
    det (fromBlocks (M.map C) (S.map C) E (Mᵀ.map C)) *
        (C (det M) ^ (m - 1) * C (det M) ^ m * C (det M) ^ (m - 1)) =
      C (det M) ^ m * det (C (det M * det M) • (1 : Matrix (Fin m) (Fin m) (Polynomial R)) -
        E * (adjugate M * S * (adjugate M)ᵀ).map C) := by
  set Mc : Matrix (Fin m) (Fin m) (Polynomial R) := M.map C with hMc
  set Sc : Matrix (Fin m) (Fin m) (Polynomial R) := S.map C with hSc
  set A : Matrix (Fin m) (Fin m) (Polynomial R) := (adjugate M).map C with hA
  set p : Polynomial R := C (det M) with hp
  have hdetMc : det Mc = p := by rw [hMc, hp]; exact (RingHom.map_det C M).symm
  have hAadj : A = adjugate Mc := by rw [hA, hMc]; exact (RingHom.map_adjugate C M)
  have hMA : Mc * A = p • 1 := by rw [hAadj, mul_adjugate, hdetMc]
  have hAM : A * Mc = p • 1 := by rw [hAadj, adjugate_mul, hdetMc]
  have hdetA : det A = p ^ (m - 1) := by rw [hAadj, det_adjugate, hdetMc, Fintype.card_fin]
  have hMT : Mᵀ.map C = Mcᵀ := by rw [hMc, transpose_map]
  rw [hMT]
  set N := fromBlocks Mc Sc E Mcᵀ
  set Q : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (Polynomial R) := fromBlocks A (-(A * Sc)) 0 (p • 1)
  set BR := p • Mcᵀ - E * A * Sc
  have hNQ : N * Q = fromBlocks (p • 1) 0 (E * A) BR := by
    simp only [N, Q, BR, fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.mul_neg,
      ← Matrix.mul_assoc, hMA, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
    congr 1
    · simp
    · abel
  have hQ : det Q = p ^ (m - 1) * p ^ m := by
    rw [det_fromBlocks_zero₂₁, hdetA, det_smul, det_one, Fintype.card_fin, mul_one]
  have hNQd : det N * det Q = p ^ m * det BR := by
    rw [← det_mul, hNQ, det_fromBlocks_zero₁₂, det_smul, det_one, Fintype.card_fin, mul_one]
  have hBR : BR * Aᵀ = C (det M * det M) • 1 - E * (adjugate M * S * (adjugate M)ᵀ).map C := by
    have h1 : Mcᵀ * Aᵀ = p • 1 := by rw [← transpose_mul, hAM, transpose_smul, transpose_one]
    have h2 : (adjugate M * S * (adjugate M)ᵀ).map C = A * Sc * Aᵀ := by
      rw [hA, hSc, ← transpose_map, Matrix.map_mul, Matrix.map_mul]
    rw [h2]
    simp only [BR, Matrix.sub_mul, Matrix.smul_mul, h1, Matrix.mul_assoc, smul_smul, hp, C_mul]
  have hdetAT : det Aᵀ = p ^ (m - 1) := by rw [det_transpose, hdetA]
  calc det N * (p ^ (m - 1) * p ^ m * p ^ (m - 1)) = (det N * det Q) * det Aᵀ := by
        rw [hQ, hdetAT]; ring
    _ = p ^ m * (det BR * det Aᵀ) := by rw [hNQd]; ring
    _ = _ := by rw [← det_mul, hBR]


/-- the rank-one block matrix determinant, in a domain with nonzero determinant -/
theorem d1Dom {R : Type} [CommRing R] [IsDomain R] (m : ℕ) (M S : Matrix (Fin m) (Fin m) R)
    (a : Fin m) (hM : det M ≠ 0) :
    det (fromBlocks (M.map C) (S.map C)
      (Matrix.of (fun (i j : Fin m) => if i = a ∧ j = a then (X : Polynomial R) else 0))
      (Mᵀ.map C)) =
      C (det M * det M) - C ((adjugate M * S * (adjugate M)ᵀ) a a) * X := by
  set Z := adjugate M * S * (adjugate M)ᵀ with hZ
  set E1 : Matrix (Fin m) (Fin m) (Polynomial R) :=
    Matrix.of (fun (i j : Fin m) => if i = a ∧ j = a then (X : Polynomial R) else 0)
  set c : Polynomial R := C (det M * det M)
  let U : Matrix (Fin m) (Fin 1) (Polynomial R) := Matrix.of fun i _ => if i = a then -X else 0
  let V : Matrix (Fin 1) (Fin m) (Polynomial R) := Matrix.of fun _ j => C (Z a j)
  have hUV : c • (1 : Matrix (Fin m) (Fin m) (Polynomial R)) - E1 * Z.map C =
      c • 1 + U * V := by
    refine Matrix.ext fun i j => ?_
    simp only [E1, U, V, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.map_apply, Fin.sum_univ_one]
    by_cases hi : i = a
    · subst hi; simp [sub_eq_add_neg]
    · simp [hi]
  have hVU : det (c • (1 : Matrix (Fin 1) (Fin 1) (Polynomial R)) + V * U) = c - C (Z a a) * X := by
    rw [Matrix.det_unique]
    simp [U, V, Matrix.mul_apply]
    ring
  have hB := blockId m M S E1
  have hW := waScaled m 1 U V c
  rw [hUV] at hB
  rw [pow_one] at hW
  have hp : C (det M) ≠ 0 := by simpa using hM
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := a.2; omega⟩
  have key : det (fromBlocks (M.map C) (S.map C) E1 (Mᵀ.map C)) * C (det M) ^ (3 * k + 3) =
      C (det M) ^ (3 * k + 3) * (c - C (Z a a) * X) := by
    have e1 : C (det M) ^ (3 * k + 3) = (C (det M) ^ (k + 1 - 1) * C (det M) ^ (k + 1) *
        C (det M) ^ (k + 1 - 1)) * c := by simp only [c, C_mul]; rw [Nat.add_sub_cancel]; ring
    rw [e1, ← mul_assoc, hB, mul_assoc, hW, hVU]
    simp only [c, C_mul, Nat.add_sub_cancel]; ring
  exact mul_left_cancel₀ (pow_ne_zero _ hp) (by rw [mul_comm] at key; exact key)

theorem zSymm {R : Type} [CommRing R] (m : ℕ) (M S : Matrix (Fin m) (Fin m) R) (hS : Sᵀ = S)
    (a b : Fin m) : (adjugate M * S * (adjugate M)ᵀ) b a = (adjugate M * S * (adjugate M)ᵀ) a b := by
  have h : (adjugate M * S * (adjugate M)ᵀ)ᵀ = adjugate M * S * (adjugate M)ᵀ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hS, Matrix.mul_assoc]
  exact congrFun (congrFun h a) b

/-- the rank-two block matrix determinant, in a domain with nonzero determinant -/
theorem d2Dom {R : Type} [CommRing R] [IsDomain R] (m : ℕ) (M S : Matrix (Fin m) (Fin m) R)
    (hS : Sᵀ = S) (a b : Fin m) (hab : a ≠ b) (hM : det M ≠ 0) :
    det (fromBlocks (M.map C) (S.map C)
      (Matrix.of (fun (i j : Fin m) =>
        if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (X : Polynomial R) else 0))
      (Mᵀ.map C)) * C (det M * det M) =
      (C (det M * det M) - C ((adjugate M * S * (adjugate M)ᵀ) a b) * X) ^ 2 -
        C ((adjugate M * S * (adjugate M)ᵀ) a a * (adjugate M * S * (adjugate M)ᵀ) b b) * X ^ 2 := by
  have hZs := zSymm m M S hS a b
  set Z := adjugate M * S * (adjugate M)ᵀ with hZ
  set E2 : Matrix (Fin m) (Fin m) (Polynomial R) := Matrix.of (fun (i j : Fin m) =>
        if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (X : Polynomial R) else 0)
  set c : Polynomial R := C (det M * det M)
  let U : Matrix (Fin m) (Fin 2) (Polynomial R) :=
    Matrix.of fun i l => if (l = 0 ∧ i = a) ∨ (l = 1 ∧ i = b) then -X else 0
  let V : Matrix (Fin 2) (Fin m) (Polynomial R) :=
    Matrix.of fun l j => if l = 0 then C (Z b j) else C (Z a j)
  have hba : b ≠ a := fun h => hab h.symm
  have hUV : c • (1 : Matrix (Fin m) (Fin m) (Polynomial R)) - E2 * Z.map C =
      c • 1 + U * V := by
    refine Matrix.ext fun i j => ?_
    simp only [E2, U, V, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.map_apply, Fin.sum_univ_two]
    by_cases hi : i = a
    · subst hi
      simp [hab, sub_eq_add_neg, Finset.sum_ite_eq', ite_and, or_and_right]
    · by_cases hj : i = b
      · subst hj
        simp [hi, hba, sub_eq_add_neg, Finset.sum_ite_eq', ite_and, or_and_right]
      · simp [hi, hj, ite_and, or_and_right]
  have hVU : det (c • (1 : Matrix (Fin 2) (Fin 2) (Polynomial R)) + V * U) =
      (c - C (Z a b) * X) ^ 2 - C (Z a a * Z b b) * X ^ 2 := by
    rw [Matrix.det_fin_two]
    simp [U, V, Matrix.mul_apply, hab, hba, ite_and, or_and_right, Finset.sum_ite_eq',
      Finset.sum_add_distrib, hZs]
    ring
  have hB := blockId m M S E2
  have hW := waScaled m 2 U V c
  rw [hUV] at hB
  have hp : C (det M) ≠ 0 := by simpa using hM
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := a.2; omega⟩
  have key : (det (fromBlocks (M.map C) (S.map C) E2 (Mᵀ.map C)) * c) * C (det M) ^ (3 * k + 3) =
      C (det M) ^ (3 * k + 3) * ((c - C (Z a b) * X) ^ 2 - C (Z a a * Z b b) * X ^ 2) := by
    have e1 : C (det M) ^ (3 * k + 3) * c = (C (det M) ^ (k + 1 - 1) * C (det M) ^ (k + 1) *
        C (det M) ^ (k + 1 - 1)) * c ^ 2 := by simp only [c, C_mul, Nat.add_sub_cancel]; ring
    rw [mul_assoc, mul_comm c, e1, ← mul_assoc, hB, mul_assoc, hW, hVU]
    simp only [c, C_mul, Nat.add_sub_cancel]; ring
  exact mul_left_cancel₀ (pow_ne_zero _ hp) (by rw [mul_comm] at key; exact key)

abbrev Gen (m : ℕ) := MvPolynomial ((Fin m × Fin m) ⊕ (Fin m × Fin m)) ℤ

noncomputable def Mg (m : ℕ) : Matrix (Fin m) (Fin m) (Gen m) := Matrix.of fun i j => MvPolynomial.X (Sum.inl (i, j))

noncomputable def Sg (m : ℕ) (sym : Bool) : Matrix (Fin m) (Fin m) (Gen m) :=
  Matrix.of fun i j => MvPolynomial.X (Sum.inr (if sym = true ∧ j < i then (j, i) else (i, j)))

noncomputable def phi {R : Type} [CommRing R] (m : ℕ) (M S : Matrix (Fin m) (Fin m) R) : Gen m →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim (fun q => M q.1 q.2) (fun q => S q.1 q.2))

theorem mapMg {R : Type} [CommRing R] (m : ℕ) (M S : Matrix (Fin m) (Fin m) R) :
    (Mg m).map (phi m M S) = M := by
  ext i j; simp [Mg, phi]

theorem mapSgF {R : Type} [CommRing R] (m : ℕ) (M S : Matrix (Fin m) (Fin m) R) :
    (Sg m false).map (phi m M S) = S := by
  ext i j; simp [Sg, phi]

theorem mapSgT {R : Type} [CommRing R] (m : ℕ) (M S : Matrix (Fin m) (Fin m) R) (hS : Sᵀ = S) :
    (Sg m true).map (phi m M S) = S := by
  ext i j
  simp only [Sg, phi, Matrix.map_apply, Matrix.of_apply]
  split_ifs with h
  · simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inr]
    exact congrFun (congrFun hS i) j
  · simp

theorem SgT_symm (m : ℕ) : (Sg m true)ᵀ = Sg m true := by
  ext i j
  simp only [Sg, Matrix.transpose_apply, Matrix.of_apply, true_and]
  rcases lt_trichotomy i j with h | h | h
  · simp [h, not_lt.mpr h.le]
  · subst h; simp
  · simp [h, not_lt.mpr h.le]

theorem detMg_ne (m : ℕ) : det (Mg m) ≠ 0 := by
  set f : MvPolynomial (Fin m × Fin m) ℤ →+* Gen m :=
    (MvPolynomial.rename (fun q : Fin m × Fin m => (Sum.inl q : (Fin m × Fin m) ⊕ (Fin m × Fin m)))).toRingHom
  have h : Mg m = f.mapMatrix (mvPolynomialX (Fin m) (Fin m) ℤ) := by
    ext i j; simp [Mg, mvPolynomialX, f]
  rw [h, ← RingHom.map_det]
  intro h0
  apply det_mvPolynomialX_ne_zero (Fin m) ℤ
  exact (MvPolynomial.rename_injective _ Sum.inl_injective) (by simpa [f] using h0)

theorem mapBlock {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (m : ℕ)
    (M S : Matrix (Fin m) (Fin m) A) (E : Matrix (Fin m) (Fin m) (Polynomial A)) :
    Polynomial.map φ (det (fromBlocks (M.map C) (S.map C) E (Mᵀ.map C))) =
      det (fromBlocks ((M.map φ).map C) ((S.map φ).map C) (E.map (Polynomial.map φ))
        ((M.map φ)ᵀ.map C)) := by
  rw [← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1
  ext (i | i) (j | j) <;> simp

theorem mapZ {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (m : ℕ)
    (M S : Matrix (Fin m) (Fin m) A) (a b : Fin m) :
    φ ((adjugate M * S * (adjugate M)ᵀ) a b) =
      (adjugate (M.map φ) * S.map φ * (adjugate (M.map φ))ᵀ) a b := by
  have hadj : (adjugate M).map φ = adjugate (M.map φ) := RingHom.map_adjugate φ M
  have h : (adjugate M * S * (adjugate M)ᵀ).map φ =
      adjugate (M.map φ) * S.map φ * (adjugate (M.map φ))ᵀ := by
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map, hadj]
  rw [← h]; rfl

theorem detMap {R : Type} [CommRing R] (m : ℕ) (M S : Matrix (Fin m) (Fin m) R) :
    phi m M S (det (Mg m)) = det M := by
  have := RingHom.map_det (phi m M S) (Mg m)
  rw [this, RingHom.mapMatrix_apply, mapMg]

theorem part2eq {R : Type} [CommRing R] (m : ℕ) (M S : Matrix (Fin m) (Fin m) R) (a : Fin m) :
    det (fromBlocks (M.map C) (S.map C)
      (Matrix.of (fun (i j : Fin m) => if i = a ∧ j = a then (X : Polynomial R) else 0))
      (Mᵀ.map C)) =
      C (det M * det M) - C ((adjugate M * S * (adjugate M)ᵀ) a a) * X := by
  have g := congrArg (Polynomial.map (phi m M S)) (d1Dom m (Mg m) (Sg m false) a (detMg_ne m))
  have hE : (Matrix.of (fun (i j : Fin m) => if i = a ∧ j = a then (X : Polynomial (Gen m)) else 0)).map
      (Polynomial.map (phi m M S)) =
      Matrix.of (fun (i j : Fin m) => if i = a ∧ j = a then (X : Polynomial R) else 0) := by
    ext i j; simp [apply_ite]
  have hZ : phi m M S ((adjugate (Mg m) * Sg m false * (adjugate (Mg m))ᵀ) a a) =
      (adjugate M * S * (adjugate M)ᵀ) a a := by rw [mapZ, mapMg, mapSgF]
  rw [mapBlock, mapMg, mapSgF, hE] at g
  rw [g]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, map_mul,
    detMap, hZ]

theorem coeffDom {R : Type} [CommRing R] [IsDomain R] (D : Polynomial R) (q z w : R) (hq : q ≠ 0)
    (h : D * C q = (C q - C z * X) ^ 2 - C w * X ^ 2) :
    D = C q - C (2 * z) * X + C (D.coeff 2) * X ^ 2 ∧ q * D.coeff 2 = z * z - w := by
  have e : (C q - C z * X) ^ 2 - C w * X ^ 2 =
      C (q * q) + C (-(q * z) - q * z) * X + C (z * z - w) * X ^ 2 := by
    simp only [map_sub, map_neg, map_mul]; ring
  rw [e] at h
  have hc : ∀ n, D.coeff n * q = (C (q * q) + C (-(q * z) - q * z) * X + C (z * z - w) * X ^ 2).coeff n := by
    intro n; rw [← h, coeff_mul_C]
  have h0 : D.coeff 0 * q = q * q := by
    rw [hc 0]; simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]; norm_num
  have h1 : D.coeff 1 * q = -(q * z) - q * z := by
    rw [hc 1]; simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]; norm_num
  have h2 : D.coeff 2 * q = z * z - w := by
    rw [hc 2]; simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]; norm_num
  have d0 : D.coeff 0 = q := mul_right_cancel₀ hq h0
  have d1 : D.coeff 1 = -(2 * z) := mul_right_cancel₀ hq (by rw [h1]; ring)
  refine ⟨?_, by rw [mul_comm, h2]⟩
  ext n
  rcases n with _ | _ | _ | n
  · simp only [coeff_add, coeff_sub, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]; norm_num [d0]
  · simp only [coeff_add, coeff_sub, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]; norm_num [d1]
  · simp only [coeff_add, coeff_sub, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]; norm_num
  · have h3 : D.coeff (n + 3) * q = 0 := by
      rw [hc]; simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; simp
    have : D.coeff (n + 3) = 0 := by
      rcases mul_eq_zero.mp h3 with h' | h'
      · exact h'
      · exact absurd h' hq
    rw [this]; simp only [coeff_add, coeff_sub, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; simp

theorem part3eq {R : Type} [CommRing R] (m : ℕ) (M S : Matrix (Fin m) (Fin m) R) (hS : Sᵀ = S)
    (a b : Fin m) (hab : a ≠ b) (D2 : Polynomial R)
    (hD2 : det (fromBlocks (M.map C) (S.map C)
      (Matrix.of (fun (i j : Fin m) =>
        if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (X : Polynomial R) else 0))
      (Mᵀ.map C)) = D2) :
    D2 = C (det M * det M) - C (2 * (adjugate M * S * (adjugate M)ᵀ) a b) * X + C (D2.coeff 2) * X ^ 2 ∧
      det M * det M * D2.coeff 2 = (adjugate M * S * (adjugate M)ᵀ) a b * (adjugate M * S * (adjugate M)ᵀ) a b -
        (adjugate M * S * (adjugate M)ᵀ) a a * (adjugate M * S * (adjugate M)ᵀ) b b := by
  have hg := d2Dom m (Mg m) (Sg m true) (SgT_symm m) a b hab (detMg_ne m)
  have hp : det (Mg m) * det (Mg m) ≠ 0 := mul_ne_zero (detMg_ne m) (detMg_ne m)
  set φ := phi m M S
  have hD : Polynomial.map φ (det (fromBlocks ((Mg m).map C) ((Sg m true).map C)
      (Matrix.of (fun (i j : Fin m) =>
        if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (X : Polynomial (Gen m)) else 0))
      ((Mg m)ᵀ.map C))) = D2 := by
    rw [mapBlock, mapMg, mapSgT m M S hS, ← hD2]
    congr 2
    ext i j; simp [apply_ite]
  have hdet : φ (det (Mg m)) = det M := detMap m M S
  have hZ : ∀ i j, φ ((adjugate (Mg m) * Sg m true * (adjugate (Mg m))ᵀ) i j) =
      (adjugate M * S * (adjugate M)ᵀ) i j := by
    intro i j; rw [mapZ, mapMg, mapSgT m M S hS]
  generalize det (fromBlocks ((Mg m).map C) ((Sg m true).map C)
      (Matrix.of (fun (i j : Fin m) =>
        if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (X : Polynomial (Gen m)) else 0))
      ((Mg m)ᵀ.map C)) = Dg at hg hD
  obtain ⟨g1, g2⟩ := coeffDom _ _ _ _ hp hg
  have hc2 : φ (Dg.coeff 2) = D2.coeff 2 := by rw [← hD, Polynomial.coeff_map]
  generalize adjugate (Mg m) * Sg m true * (adjugate (Mg m))ᵀ = Zg at g1 g2 hZ
  generalize adjugate M * S * (adjugate M)ᵀ = Z at hZ ⊢
  generalize det (Mg m) = pg at g1 g2 hdet
  constructor
  · have := congrArg (Polynomial.map φ) g1
    rw [hD] at this
    conv_lhs => rw [this]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_pow, map_mul, map_ofNat, Polynomial.map_ofNat, hZ, hc2, hdet]
  · have := congrArg φ g2
    simpa only [map_mul, map_sub, hZ, hc2, hdet] using this

end PEqualNP.Outside.L_lib_7372

theorem PEqualNP.Outside.L_lib_7372 : (∀ (R S : Type) [CommRing R] [CommRing S] (f : RingHom R S) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) R),
  let Af : Matrix (Fin n) (Fin n) S := Matrix.map A (fun x => f x)
  let revR : Polynomial R :=
    Matrix.det
      ((1 : Matrix (Fin n) (Fin n) (Polynomial R)) -
        ((Polynomial.X : Polynomial R) • Matrix.map A (fun x => Polynomial.C x)))
  let revS : Polynomial S :=
    Matrix.det
      ((1 : Matrix (Fin n) (Fin n) (Polynomial S)) -
        ((Polynomial.X : Polynomial S) • Matrix.map Af (fun x => Polynomial.C x)))
  Matrix.charpoly Af = Polynomial.map f (Matrix.charpoly A) ∧
  revS = Polynomial.map f revR ∧
  ((∃ p : Polynomial R, Matrix.charpoly A = p * p) →
    ∃ q : Polynomial S, Matrix.charpoly Af = q * q) ∧
  ((∃ p : Polynomial R, revR = p * p) →
    ∃ q : Polynomial S, revS = q * q)) ∧
(∀ (R : Type) [CommRing R] (m : ℕ) (M S : Matrix (Fin m) (Fin m) R) (a : Fin m),
  let p0 : R := Matrix.det M
  let Z : Matrix (Fin m) (Fin m) R :=
    Matrix.adjugate M * S * Matrix.transpose (Matrix.adjugate M)
  let E1 : Matrix (Fin m) (Fin m) (Polynomial R) :=
    Matrix.of (fun (i j : Fin m) =>
      if i = a ∧ j = a then (Polynomial.X : Polynomial R) else (0 : Polynomial R))
  let D1 : Polynomial R :=
    Matrix.det
      (Matrix.fromBlocks
        (Matrix.map M (fun x => Polynomial.C x))
        (Matrix.map S (fun x => Polynomial.C x))
        E1
        (Matrix.map (Matrix.transpose M) (fun x => Polynomial.C x)))
  D1 = Polynomial.C (p0 * p0) - Polynomial.C (Z a a) * (Polynomial.X : Polynomial R) ∧
  ((∀ x y : R, x * y = (0 : R) → x = (0 : R) ∨ y = (0 : R)) →
    Z a a ≠ (0 : R) → ¬ ∃ q : Polynomial R, D1 = q * q)) ∧
(∀ (R : Type) [CommRing R] (m : ℕ) (M S : Matrix (Fin m) (Fin m) R),
  Matrix.transpose S = S →
  ∀ (a b : Fin m), a ≠ b →
    let p0 : R := Matrix.det M
    let Z : Matrix (Fin m) (Fin m) R :=
      Matrix.adjugate M * S * Matrix.transpose (Matrix.adjugate M)
    let E2 : Matrix (Fin m) (Fin m) (Polynomial R) :=
      Matrix.of (fun (i j : Fin m) =>
        if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (Polynomial.X : Polynomial R)
        else (0 : Polynomial R))
    let D2 : Polynomial R :=
      Matrix.det
        (Matrix.fromBlocks
          (Matrix.map M (fun x => Polynomial.C x))
          (Matrix.map S (fun x => Polynomial.C x))
          E2
          (Matrix.map (Matrix.transpose M) (fun x => Polynomial.C x)))
    D2 =
      Polynomial.C (p0 * p0) -
        Polynomial.C ((2 : R) * Z a b) * (Polynomial.X : Polynomial R) +
        Polynomial.C (D2.coeff (2 : ℕ)) * (Polynomial.X : Polynomial R) ^ (2 : ℕ) ∧
    (p0 * p0) * D2.coeff (2 : ℕ) = Z a b * Z a b - Z a a * Z b b ∧
    ((2 : R) * Z a b) * ((2 : R) * Z a b) -
      (4 : R) * (p0 * p0) * D2.coeff (2 : ℕ) =
      (4 : R) * Z a a * Z b b ∧
    ((∀ x y : R, x * y = (0 : R) → x = (0 : R) ∨ y = (0 : R)) →
      (2 : R) ≠ (0 : R) → Z a a ≠ (0 : R) → Z b b ≠ (0 : R) →
      ¬ ∃ q : Polynomial R, D2 = q * q)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R S _ _ f n A Af revR revS
    have h1 : Matrix.charpoly Af = Polynomial.map f (Matrix.charpoly A) := Matrix.charpoly_map A f
    have h2 : revS = Polynomial.map f revR := by
      simp only [revS, revR, Af]
      rw [← Polynomial.coe_mapRingHom, RingHom.map_det]
      congr 1
      refine Matrix.ext fun i j => ?_
      simp [Matrix.one_apply, apply_ite]
    refine ⟨h1, h2, ?_, ?_⟩
    · rintro ⟨p, hp⟩
      exact ⟨p.map f, by rw [h1, hp, Polynomial.map_mul]⟩
    · rintro ⟨p, hp⟩
      exact ⟨p.map f, by rw [h2, hp, Polynomial.map_mul]⟩
  · intro R _ m M S a p0 Z E1 D1
    have hD : D1 = Polynomial.C (p0 * p0) - Polynomial.C (Z a a) * Polynomial.X :=
      PEqualNP.Outside.L_lib_7372.part2eq m M S a
    refine ⟨hD, ?_⟩
    rintro hdom hZ ⟨q, hq⟩
    haveI : NoZeroDivisors R := ⟨fun h => hdom _ _ h⟩
    haveI : Nontrivial R := ⟨⟨_, _, hZ⟩⟩
    have hlin : D1 = Polynomial.C (-(Z a a)) * Polynomial.X + Polynomial.C (p0 * p0) := by
      rw [hD, Polynomial.C_neg]; ring
    have hdeg : D1.natDegree = 1 := by rw [hlin]; exact Polynomial.natDegree_linear (neg_ne_zero.mpr hZ)
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      rw [hq] at hdeg
      simp at hdeg
    rw [hq, Polynomial.natDegree_mul hq0 hq0] at hdeg
    omega
  · intro R _ m M S hS a b hab p0 Z E2 D2
    obtain ⟨e1, e2⟩ := PEqualNP.Outside.L_lib_7372.part3eq m M S hS a b hab D2 rfl
    refine ⟨e1, e2, by linear_combination (-4 : R) * e2, ?_⟩
    rintro hdom h2 hZa hZb ⟨q, hq⟩
    haveI : NoZeroDivisors R := ⟨fun h => hdom _ _ h⟩
    haveI : Nontrivial R := ⟨⟨_, _, h2⟩⟩
    set c2 := D2.coeff 2 with hc2
    have hquad : D2 = Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C (-(2 * Z a b)) * Polynomial.X +
        Polynomial.C (p0 * p0) := by
      conv_lhs => rw [e1]
      rw [Polynomial.C_neg]; ring
    have hle : q.natDegree ≤ 1 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · have h3 : D2.natDegree ≤ 2 := by rw [hquad]; exact Polynomial.natDegree_quadratic_le
        rw [hq, Polynomial.natDegree_mul hq0 hq0] at h3
        omega
    set s := q.coeff 0
    set t := q.coeff 1
    have hqf : q = Polynomial.C t * Polynomial.X + Polynomial.C s := Polynomial.eq_X_add_C_of_natDegree_le_one hle
    have L : Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C (-(2 * Z a b)) * Polynomial.X +
        Polynomial.C (p0 * p0) =
        Polynomial.C (t * t) * Polynomial.X ^ 2 + Polynomial.C (t * s + t * s) * Polynomial.X +
          Polynomial.C (s * s) := by
      rw [← hquad, hq, hqf]
      simp only [map_add, map_mul]
      ring
    have k0 : p0 * p0 = s * s := by
      have := congrArg (fun r : Polynomial R => r.coeff 0) L
      simpa [Polynomial.coeff_C, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using this
    have k1 : -(2 * Z a b) = t * s + t * s := by
      have := congrArg (fun r : Polynomial R => r.coeff 1) L
      simpa [Polynomial.coeff_C, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using this
    have k2 : c2 = t * t := by
      have := congrArg (fun r : Polynomial R => r.coeff 2) L
      simpa [Polynomial.coeff_C, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using this
    have hzero : (2 : R) * 2 * (Z a a * Z b b) = 0 := by
      linear_combination 4 * e2 + (-4 * c2) * k0 + (-4 * s * s) * k2 + (-2 * Z a b + 2 * t * s) * k1
    exact mul_ne_zero (mul_ne_zero h2 h2) (mul_ne_zero hZa hZb) hzero
