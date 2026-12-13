import NatCertificate

private theorem witnessPoints :
    intSortedPoints (43 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 17459442000 =
      [0, 0, 4190266080, 4190266080, 11174042880, 11174042880, 33056543520, 33056543520, 36781224480, 36781224480, 56335799520, 56335799520, 58663725120, 58663725120, 62853991200, 72165693600, 72165693600, 81011810880, 81011810880, 98238460320, 98238460320] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 43 7 17459442000 = 21882500640 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 43 7 0 21882500640 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 43 7 1 21882500640 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 43 7 2 21882500640 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 43 7 3 21882500640 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 43 7 4 21882500640 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 43 7 5 21882500640 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 43 7 6 21882500640 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 43 7 7 21882500640 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 43 7 8 21882500640 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 43 7 9 21882500640 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 43 7 10 21882500640 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 43 7 11 21882500640 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 43 7 12 21882500640 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 43 7 13 21882500640 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 43 7 14 21882500640 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 43 7 15 21882500640 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 43 7 16 21882500640 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 43 7 17 21882500640 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 43 7 18 21882500640 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 43 7 19 21882500640 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 43 7 20 21882500640 = true := by
  decide +kernel

theorem exactSample_43_7 :
    ramseyMaxGap ((43 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((21882500640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 43 7 (by decide) 21882500640 17459442000 ?_ witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
