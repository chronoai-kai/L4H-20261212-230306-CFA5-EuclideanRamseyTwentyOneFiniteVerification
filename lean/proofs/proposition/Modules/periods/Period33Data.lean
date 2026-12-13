import TableIntervals

def accepted33 : List (ℕ × ℤ) :=
  [(3,14965236000),
  (4,17625722400),
  (6,18157819680),
  (38,18357356160),
  (49,18157819680),
  (53,17692234560),
  (112,17692234560),
  (116,18157819680),
  (127,18357356160),
  (159,18157819680),
  (161,17625722400),
  (162,14965236000)]

def rejected33_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,72165693600),
  (2,67509842400),
  (5,15131516400),
  (7,21766104360),
  (8,1163962800),
  (9,32823750960),
  (10,30263032800),
  (11,2560718160),
  (12,18157819680),
  (13,16295479200),
  (14,30961410480),
  (15,3491888400),
  (16,2327925600),
  (17,5587021440),
  (18,5587021440),
  (19,1629547920),
  (20,51214363200),
  (21,55870214400),
  (22,0)]

def rejected33_1 : List (ℕ × ℤ) :=
  [(23,8147739600),
  (24,3491888400),
  (25,7610526000),
  (26,32590958400),
  (27,2095133040),
  (28,61690028400),
  (29,10475665200),
  (30,0),
  (31,4423058640),
  (32,28866277440),
  (33,7682154480),
  (34,23977633680),
  (35,3312817200),
  (36,2793510720),
  (37,7216569360),
  (39,3491888400),
  (40,44230586400),
  (41,20485745280),
  (42,16062686640),
  (43,30263032800)]

def rejected33_2 : List (ℕ × ℤ) :=
  [(44,0),
  (45,3491888400),
  (46,3724680960),
  (47,465585120),
  (48,18157819680),
  (50,2327925600),
  (51,31426995600),
  (52,465585120),
  (54,43299416160),
  (55,12803590800),
  (56,8147739600),
  (57,28633484880),
  (58,26489342880),
  (59,5121436320),
  (60,0),
  (61,4481256780),
  (62,57034177200),
  (63,52378326000),
  (64,24210426240),
  (65,4655851200)]

def rejected33_3 : List (ℕ × ℤ) :=
  [(66,0),
  (67,10941250320),
  (68,2793510720),
  (69,24443218800),
  (70,9311702400),
  (71,4423058640),
  (72,32125373280),
  (73,1396755360),
  (74,5121436320),
  (75,3491888400),
  (76,752099040),
  (77,2560718160),
  (78,14433138720),
  (79,1880247600),
  (80,11639628000),
  (81,45394549200),
  (82,40738698000),
  (83,74493619200),
  (84,69837768000),
  (85,26771144400)]

def rejected33_4 : List (ℕ × ℤ) :=
  [(86,7700061600),
  (87,10941250320),
  (88,0),
  (89,2274204240),
  (90,0),
  (91,6750984240),
  (92,3026303280),
  (93,6285399120),
  (94,931170240),
  (95,8147739600),
  (96,13967553600),
  (97,3957473520),
  (98,27469522080),
  (99,7682154480),
  (100,3491888400),
  (101,14200346160),
  (102,62853991200),
  (103,58198140000),
  (104,33929515620),
  (105,3491888400)]

def rejected33_5 : List (ℕ × ℤ) :=
  [(106,5819814000),
  (107,11921429520),
  (108,9777287520),
  (109,4190266080),
  (110,0),
  (111,46791304560),
  (113,9544494960),
  (114,6983776800),
  (115,5819814000),
  (117,20252952720),
  (118,4888643760),
  (119,698377680),
  (120,0),
  (121,2560718160),
  (122,8147739600),
  (123,22348085760),
  (124,17925027120),
  (125,71001730800),
  (126,2793510720),
  (128,6052606560)]

def rejected33_6 : List (ℕ × ℤ) :=
  [(129,35617261680),
  (130,7162848000),
  (131,10708457760),
  (132,0),
  (133,9544494960),
  (134,232792560),
  (135,3491888400),
  (136,11639628000),
  (137,53542288800),
  (138,36315639360),
  (139,5819814000),
  (140,19160618400),
  (141,12570798240),
  (142,8846117280),
  (143,2560718160),
  (144,59362102800),
  (145,45394549200),
  (146,36781224480),
  (147,6983776800),
  (148,24908803920)]

def rejected33_7 : List (ℕ × ℤ) :=
  [(149,13734761040),
  (150,0),
  (151,931170240),
  (152,22115293200),
  (153,14665931280),
  (154,0),
  (155,8147739600),
  (156,1396755360),
  (157,18623404800),
  (158,10126476360),
  (160,23279256000),
  (163,47722474800),
  (164,43066623600)]

def rejected33 : List (ℕ × ℤ) := rejected33_0 ++ rejected33_1 ++ rejected33_2 ++ rejected33_3 ++ rejected33_4 ++ rejected33_5 ++ rejected33_6 ++ rejected33_7

theorem checked_keys_33 : (accepted33.map Prod.fst).toFinset ∪
    (rejected33.map Prod.fst).toFinset = Finset.range (5*33) := by
  decide +kernel

theorem period_card_33 : (tablePeriodIntervals 33 accepted33).card = 12 := by
  decide +kernel

theorem admissible_33 : ∀ entry ∈ accepted33, tableEntryAdmissible 33 entry := by
  intro entry member
  simp only [accepted33, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [tableEntryAdmissible, maximumGapScale]

private theorem rejection_0 : rejectionChecks 33 rejected33_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 33 rejected33_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 33 rejected33_2 = true := by
  decide +kernel

private theorem rejection_3 : rejectionChecks 33 rejected33_3 = true := by
  decide +kernel

private theorem rejection_4 : rejectionChecks 33 rejected33_4 = true := by
  decide +kernel

private theorem rejection_5 : rejectionChecks 33 rejected33_5 = true := by
  decide +kernel

private theorem rejection_6 : rejectionChecks 33 rejected33_6 = true := by
  decide +kernel

private theorem rejection_7 : rejectionChecks 33 rejected33_7 = true := by
  decide +kernel

theorem checked_rejections_33 : ∀ entry ∈ rejected33,
    (((33-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((33 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 33 (by decide)
  simp only [rejected33, rejectionChecks_append,
    show (rejectionChecks 33 rejected33_0) = true from rejection_0, show (rejectionChecks 33 rejected33_1) = true from rejection_1, show (rejectionChecks 33 rejected33_2) = true from rejection_2, show (rejectionChecks 33 rejected33_3) = true from rejection_3, show (rejectionChecks 33 rejected33_4) = true from rejection_4, show (rejectionChecks 33 rejected33_5) = true from rejection_5, show (rejectionChecks 33 rejected33_6) = true from rejection_6, show (rejectionChecks 33 rejected33_7) = true from rejection_7, Bool.and_true]
