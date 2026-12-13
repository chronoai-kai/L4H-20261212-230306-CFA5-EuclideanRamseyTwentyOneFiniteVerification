import NatCertificate

private theorem witnessPoints :
    intSortedPoints (65 * maximumGapScale : ℕ) 21
      (96 * (maximumGapScale / 10) : ℕ) 27136961280 =
      [0, 7648898400, 11972188800, 17093625120, 20086672320, 23678328960, 40572417600, 41703124320, 48620388960, 50881802400, 62188869600, 63984697920, 66179599200, 76821544800, 81942981120, 87796051200, 91853292960, 101830116960, 107217601920, 139143438720, 139143438720] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 65 96 27136961280 = 31925836800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 65 96 0 31925836800 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 65 96 1 31925836800 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 65 96 2 31925836800 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 65 96 3 31925836800 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 65 96 4 31925836800 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 65 96 5 31925836800 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 65 96 6 31925836800 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 65 96 7 31925836800 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 65 96 8 31925836800 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 65 96 9 31925836800 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 65 96 10 31925836800 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 65 96 11 31925836800 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 65 96 12 31925836800 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 65 96 13 31925836800 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 65 96 14 31925836800 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 65 96 15 31925836800 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 65 96 16 31925836800 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 65 96 17 31925836800 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 65 96 18 31925836800 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 65 96 19 31925836800 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 65 96 20 31925836800 = true := by
  decide +kernel

theorem exactSample_65_96 :
    ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((96 : ℕ) : ℝ)/10) =
      ((31925836800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 65 96 (by decide) 31925836800 27136961280 ?_ witnessGap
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
