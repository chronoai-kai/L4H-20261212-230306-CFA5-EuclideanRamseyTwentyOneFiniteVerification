import NatCertificate

private theorem witnessPoints :
    intSortedPoints (41 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 23498354880 =
      [0, 10626295680, 10681070400, 14378364000, 16377641280, 16569352800, 16569352800, 38753114400, 38890051200, 44723558880, 50118868800, 53679225600, 53761387680, 61155974880, 61183362240, 71015424480, 76219022880, 76383347040, 81997755840, 94869815040, 94979364480] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 41 4 23498354880 = 22183761600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 41 4 0 22183761600 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 41 4 1 22183761600 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 41 4 2 22183761600 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 41 4 3 22183761600 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 41 4 4 22183761600 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 41 4 5 22183761600 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 41 4 6 22183761600 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 41 4 7 22183761600 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 41 4 8 22183761600 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 41 4 9 22183761600 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 41 4 10 22183761600 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 41 4 11 22183761600 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 41 4 12 22183761600 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 41 4 13 22183761600 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 41 4 14 22183761600 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 41 4 15 22183761600 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 41 4 16 22183761600 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 41 4 17 22183761600 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 41 4 18 22183761600 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 41 4 19 22183761600 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 41 4 20 22183761600 = true := by
  decide +kernel

theorem exactSample_41_4 :
    ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((22183761600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 41 4 (by decide) 22183761600 23498354880 ?_ witnessGap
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
