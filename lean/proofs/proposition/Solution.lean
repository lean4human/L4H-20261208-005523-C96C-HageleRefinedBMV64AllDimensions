-- trureturing-ref: 5946c2135a8058501e3e5253290a7f766ae1443c
import Target
import D5.S3.Quantum.Analysis.RefinedBMV67
import Mathlib.Tactic.NormNum

private theorem re_wordSum {α : Type} (words : List α) (f : α → ℂ) :
    ((words.map f).sum).re = (words.map fun w => (f w).re).sum := by
  induction words with
  | nil => simp
  | cons w ws ih => simp [Complex.add_re, ih]

private theorem re_meanTrace {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    (Hagele64.meanTrace A B).re =
      ((Hagele64.words 6 4).map fun w => (Matrix.trace (Hagele64.evalWord A B w)).re).sum / 210 := by
  rw [Hagele64.meanTrace, div_eq_mul_inv, Complex.mul_re, re_wordSum]
  norm_num [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, div_eq_mul_inv]

private theorem words_eq (a b : ℕ) :
    Hagele64.words a b = RefinedBMV.balancedWords a b := by
  induction a generalizing b with
  | zero =>
    induction b with
    | zero => simp only [Hagele64.words, RefinedBMV.balancedWords]
    | succ b ih => simp only [Hagele64.words, RefinedBMV.balancedWords, ih]
  | succ a ihA =>
    induction b with
    | zero => simp only [Hagele64.words, RefinedBMV.balancedWords, ihA]
    | succ b ihB => simp only [Hagele64.words, RefinedBMV.balancedWords, ihA, ihB]

private theorem evalWord_eq {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (w : List Bool) :
    Hagele64.evalWord A B w = RefinedBMV.evalWord A B w := by
  induction w with
  | nil => rfl
  | cons letter w ih =>
    cases letter <;> simp [Hagele64.evalWord, RefinedBMV.evalWord, ih]

theorem wishpool_solution : wishpool_target_prop := by
  intro d H K hH hK
  rw [re_meanTrace, words_eq]
  simp only [evalWord_eq]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 210)).2
  rw [mul_comm]
  exact RefinedBMV.exponential_bound64 H K hH hK
