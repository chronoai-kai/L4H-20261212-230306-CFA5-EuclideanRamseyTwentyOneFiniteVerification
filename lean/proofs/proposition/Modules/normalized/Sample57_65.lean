import NatCertificate

private theorem witnessPoints :
    intSortedPoints (57 * maximumGapScale : ℕ) 21
      (65 * (maximumGapScale / 10) : ℕ) 95444949600 =
      [0, 0, 13967553600, 13967553600, 22115293200, 22115293200, 38410772400, 38410772400, 39574735200, 39574735200, 50050400400, 50050400400, 53542288800, 73329656400, 73329656400, 76821544800, 76821544800, 108248540400, 108248540400, 125707982400, 125707982400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 57 65 95444949600 = 31426995600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 57 65 0 31426995600 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 57 65 1 31426995600 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 57 65 2 31426995600 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 57 65 3 31426995600 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 57 65 4 31426995600 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 57 65 5 31426995600 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 57 65 6 31426995600 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 57 65 7 31426995600 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 57 65 8 31426995600 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 57 65 9 31426995600 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 57 65 10 31426995600 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 57 65 11 31426995600 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 57 65 12 31426995600 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 57 65 13 31426995600 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 57 65 14 31426995600 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 57 65 15 31426995600 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 57 65 16 31426995600 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 57 65 17 31426995600 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 57 65 18 31426995600 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 57 65 19 31426995600 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 57 65 20 31426995600 = true := by
  decide +kernel

theorem exactSample_57_65 :
    ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((65 : ℕ) : ℝ)/10) =
      ((31426995600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 57 65 (by decide) 31426995600 95444949600 ?_ witnessGap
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
