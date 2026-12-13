import NatCertificate

private theorem witnessPoints :
    intSortedPoints (52 * maximumGapScale : ℕ) 21
      (9 * (maximumGapScale / 10) : ℕ) 55559824320 =
      [0, 0, 1551950400, 3802278480, 13113980880, 15829894080, 22037695680, 23667243600, 26693546880, 26771144400, 27314327040, 32978946000, 56568592080, 56568592080, 63397173840, 75424789440, 82253371200, 103747884240, 107394967680, 108636528000, 113680366800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 52 9 55559824320 = 23589646080 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 52 9 0 23589646080 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 52 9 1 23589646080 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 52 9 2 23589646080 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 52 9 3 23589646080 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 52 9 4 23589646080 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 52 9 5 23589646080 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 52 9 6 23589646080 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 52 9 7 23589646080 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 52 9 8 23589646080 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 52 9 9 23589646080 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 52 9 10 23589646080 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 52 9 11 23589646080 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 52 9 12 23589646080 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 52 9 13 23589646080 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 52 9 14 23589646080 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 52 9 15 23589646080 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 52 9 16 23589646080 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 52 9 17 23589646080 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 52 9 18 23589646080 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 52 9 19 23589646080 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 52 9 20 23589646080 = true := by
  decide +kernel

theorem exactSample_52_9 :
    ramseyMaxGap ((52 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((23589646080 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 52 9 (by decide) 23589646080 55559824320 ?_ witnessGap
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
