import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/- Word enumeration and evaluation adapted from trureturing (Apache-2.0),
   D5/S3/Quantum/Analysis/RefinedBMVWords.lean at
   5946c2135a8058501e3e5253290a7f766ae1443c. -/

/-- Enumerate each ordered word with the specified letter counts. -/
def Hagele64.words : ℕ → ℕ → List (List Bool)
  | 0, 0 => [[]]
  | 0, b + 1 => (words 0 b).map (false :: ·)
  | a + 1, 0 => (words a 0).map (true :: ·)
  | a + 1, b + 1 =>
    (words a (b + 1)).map (true :: ·) ++ (words (a + 1) b).map (false :: ·)

/-- Multiply in the listed order, with true denoting the first matrix. -/
noncomputable def Hagele64.evalWord {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    List Bool → Matrix (Fin d) (Fin d) ℂ
  | [] => 1
  | true :: w => A * evalWord A B w
  | false :: w => B * evalWord A B w

/-- Average the ordinary traces of the 210 words with six first and four second letters. -/
noncomputable def Hagele64.meanTrace {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  ((words 6 4).map (fun w => Matrix.trace (evalWord A B w))).sum / 210

/-- The left inequality in Hägele's equation (1) at (6,4), for every finite size. -/
def Hagele64.Goal : Prop :=
  ∀ (d : ℕ) (H K : Matrix (Fin d) (Fin d) ℂ),
    H.IsHermitian → K.IsHermitian →
    (Matrix.trace (NormedSpace.exp ((6 : ℝ) • H + (4 : ℝ) • K))).re ≤
      (meanTrace (NormedSpace.exp H) (NormedSpace.exp K)).re

def wishpool_target_prop : Prop := Hagele64.Goal
