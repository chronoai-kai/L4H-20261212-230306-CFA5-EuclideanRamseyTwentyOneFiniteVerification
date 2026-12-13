import NatCertificate

private theorem witnessPoints :
    intSortedPoints (19 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 8147739600 =
      [0, 0, 465585120, 465585120, 2793510720, 2793510720, 13501968480, 13501968480, 14433138720, 14433138720, 22813670880, 22813670880, 25141596480, 25141596480, 25607181600, 30263032800, 30263032800, 35384469120, 35384469120, 41437075680, 41437075680] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 19 3 8147739600 = 10708457760 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 19 3 0 10708457760 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 19 3 1 10708457760 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 19 3 2 10708457760 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 19 3 3 10708457760 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 19 3 4 10708457760 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 19 3 5 10708457760 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 19 3 6 10708457760 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 19 3 7 10708457760 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 19 3 8 10708457760 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 19 3 9 10708457760 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 19 3 10 10708457760 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 19 3 11 10708457760 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 19 3 12 10708457760 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 19 3 13 10708457760 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 19 3 14 10708457760 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 19 3 15 10708457760 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 19 3 16 10708457760 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 19 3 17 10708457760 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 19 3 18 10708457760 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 19 3 19 10708457760 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 19 3 20 10708457760 = true := by
  decide +kernel

theorem exactSample_19_3 :
    ramseyMaxGap ((19 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((10708457760 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 19 3 (by decide) 10708457760 8147739600 ?_ witnessGap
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
