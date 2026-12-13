import NatCertificate

private theorem witnessPoints :
    intSortedPoints (46 * maximumGapScale : ℕ) 21
      (111 * (maximumGapScale / 10) : ℕ) 67044257280 =
      [0, 8613324720, 14200346160, 22348085760, 33754921200, 58663725120, 58663725120, 59594895360, 65181916800, 66345879600, 67975427520, 79149470400, 83805321600, 84969284400, 87762795120, 89625135600, 98005667760, 100566385920, 101730348720, 102428726400, 106386199920] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 46 111 67044257280 = 24908803920 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 46 111 0 24908803920 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 46 111 1 24908803920 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 46 111 2 24908803920 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 46 111 3 24908803920 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 46 111 4 24908803920 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 46 111 5 24908803920 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 46 111 6 24908803920 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 46 111 7 24908803920 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 46 111 8 24908803920 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 46 111 9 24908803920 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 46 111 10 24908803920 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 46 111 11 24908803920 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 46 111 12 24908803920 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 46 111 13 24908803920 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 46 111 14 24908803920 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 46 111 15 24908803920 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 46 111 16 24908803920 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 46 111 17 24908803920 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 46 111 18 24908803920 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 46 111 19 24908803920 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 46 111 20 24908803920 = true := by
  decide +kernel

theorem exactSample_46_111 :
    ramseyMaxGap ((46 : ℕ) : ℝ) 21 (((111 : ℕ) : ℝ)/10) =
      ((24908803920 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 46 111 (by decide) 24908803920 67044257280 ?_ witnessGap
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
