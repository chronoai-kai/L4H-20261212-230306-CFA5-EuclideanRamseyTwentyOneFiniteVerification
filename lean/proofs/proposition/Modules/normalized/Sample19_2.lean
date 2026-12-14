import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 266048640 (.node 126977760 (.node 51731680 (.leaf 0) (.leaf 66512160)) (.node 166280400 (.leaf 155195040) (.leaf 232792560))) (.node 465585120 (.node 423259200 (.leaf 310390080) (.leaf 429770880)) (.node 532097280 (.leaf 517316800) (.leaf 629909280))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 982901920 (.node 843873030 (.node 775975200 (.leaf 752099040) (.leaf 814773960)) (.node 872972100 (.leaf 853572720) (.leaf 931170240))) (.node 1086365280 (.node 1038612960 (.leaf 997682400) (.leaf 1058148000)) (.node 1163962800 (.leaf 1097450640) (.leaf 1197218880))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 724243520 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 1707145440 (.node 1448487040 (.node 1360941120 (.leaf 1354429440) (.leaf 1396755360)) (.node 1561079520 (.leaf 1463267520) (.leaf 1687746060))) (.node 1862340480 (.node 1784742960 (.leaf 1745944200) (.leaf 1804142340)) (.node 1928852640 (.leaf 1914072160) (.leaf 1969783200))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 2292111360 (.node 2095133040 (.node 2028620880 (.leaf 2017535520) (.leaf 2043401360)) (.node 2172730560 (.leaf 2128389120) (.leaf 2285599680))) (.node 2492249760 (.node 2327925600 (.leaf 2300538240) (.leaf 2394437760)) (.node 2618916300 (.leaf 2581881120) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 1989318240 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1241560320 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 2920488480 (.node 2793510720 (.node 2677114440 (.leaf 2648015370) (.leaf 2715913200)) (.node 2860022880 (.leaf 2845242400) (.leaf 2900953440))) (.node 3026303280 (.node 2959791120 (.leaf 2948705760) (.leaf 2974571600)) (.node 3103900800 (.leaf 3059559360) (.leaf 3216769920))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 3591656640 (.node 3513051360 (.node 3259095840 (.leaf 3231708480) (.leaf 3325608000)) (.node 3569485920 (.leaf 3550086540) (.leaf 3579185610))) (.node 3724680960 (.node 3647083440 (.leaf 3608284680) (.leaf 3691424880)) (.node 3791193120 (.leaf 3776412640) (.leaf 3832123680))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 3223281600 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 4256778240 (.node 4147940160 (.node 3957473520 (.leaf 3905741840) (.leaf 4035071040)) (.node 4162878720 (.leaf 4154451840) (.leaf 4190266080))) (.node 4481256780 (.node 4440965760 (.leaf 4423058640) (.leaf 4444221600)) (.node 4510355850 (.leaf 4500656160) (.leaf 4522826880))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 4888643760 (.node 4707582880 (.node 4622595120 (.leaf 4578253680) (.leaf 4655851200)) (.node 4763293920 (.leaf 4722363360) (.leaf 4811046240))) (.node 5094048960 (.node 4966241280 (.leaf 4902337440) (.leaf 5079110400)) (.node 5187948480 (.leaf 5121436320) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 4539454920 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 3879876000 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 2638315680 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 5453997120 (.node 5393027640 (.node 5372136000 (.leaf 5354228880) (.leaf 5375391840)) (.node 5431826400 (.leaf 5412427020) (.leaf 5441526090))) (.node 5638753120 (.node 5553765360 (.leaf 5470625160) (.leaf 5587021440)) (.node 5694464160 (.leaf 5653533600) (.leaf 5819814000))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 6303306240 (.node 6119118720 (.node 6010280640 (.leaf 5897411520) (.leaf 6052606560)) (.node 6169002840 (.leaf 6156069920) (.leaf 6285399120))) (.node 6362996640 (.node 6324197880 (.leaf 6306562080) (.leaf 6343597260)) (.node 6385167360 (.leaf 6372696330) (.leaf 6401795400))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 5833507680 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 6850752480 (.node 6625634400 (.node 6584703840 (.leaf 6518191680) (.leaf 6602843520)) (.node 6764677920 (.leaf 6750984240) (.leaf 6828581760))) (.node 7087240160 (.node 6957910960 (.leaf 6941450880) (.leaf 6983776800)) (.node 7234476480 (.leaf 7216569360) (.leaf 7237732320))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 7515874080 (.node 7332965640 (.node 7294166880 (.leaf 7274767500) (.leaf 7316337600)) (.node 7449361920 (.leaf 7416105840) (.leaf 7504136640))) (.node 7695848160 (.node 7556804640 (.leaf 7534013760) (.leaf 7682154480)) (.node 7781922720 (.leaf 7759752000) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 7255368120 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 6484935600 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 8186538360 (.node 8147739600 (.node 7914947040 (.leaf 7889081200) (.leaf 8018410400)) (.node 8168902560 (.leaf 8165646720) (.leaf 8176838670))) (.node 8264135880 (.node 8225337120 (.leaf 8205937740) (.leaf 8247507840)) (.node 8380532160 (.leaf 8347276080) (.leaf 8435306880))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 8949580640 (.node 8713092960 (.node 8613324720 (.leaf 8465184000) (.leaf 8690922240)) (.node 8820251440 (.leaf 8774488800) (.leaf 8846117280))) (.node 9100072800 (.node 9078909840 (.leaf 9001312320) (.leaf 9096816960)) (.node 9117708600 (.leaf 9108008910) (.leaf 9137107980))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 8447044320 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 9415165760 (.node 9311702400 (.node 9195306120 (.leaf 9178678080) (.leaf 9278446320)) (.node 9378214560 (.leaf 9366477120) (.leaf 9396354240))) (.node 9777287520 (.node 9644263200 (.leaf 9622092480) (.leaf 9705659040)) (.node 9910311840 (.leaf 9880750880) (.leaf 9932482560))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 10109848320 (.node 10048878840 (.node 10031243040 (.leaf 10027987200) (.leaf 10039179150)) (.node 10087677600 (.leaf 10068278220) (.leaf 10105935840))) (.node 10327524480 (.node 10242872640 (.leaf 10139409280) (.leaf 10297647360)) (.node 10553262720 (.leaf 10346336000) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 10010080080 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 9156507360 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 7843318560 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 5224899680 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 10941250320 (.node 10708457760 (.node 10623805920 (.leaf 10592061480) (.leaf 10636829280)) (.node 10841482080 (.leaf 10811921120) (.leaf 10863652800))) (.node 10980049080 (.node 10962413280 (.leaf 10959157440) (.leaf 10970349390)) (.node 11018847840 (.leaf 10999448460) (.leaf 11037106080))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 11554976160 (.node 11258694720 (.node 11174042880 (.leaf 11070579520) (.leaf 11245671360)) (.node 11484432960 (.leaf 11277506240) (.leaf 11506603680))) (.node 11772652320 (.node 11639628000 (.leaf 11567999520) (.leaf 11743091360)) (.node 11872420560 (.leaf 11794823040) (.leaf 11901519630))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 11041018560 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 12189864960 (.node 11972188800 (.node 11950018080 (.leaf 11930618700) (.leaf 11968276320)) (.node 12105213120 (.leaf 12001749760) (.leaf 12176841600))) (.node 12486146400 (.node 12415603200 (.leaf 12260408160) (.leaf 12437773920)) (.node 12570798240 (.leaf 12499169760) (.leaf 12674261600))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 25694478810 (.node 12764792040 (.node 12725993280 (.leaf 12707735040) (.leaf 12745392660)) (.node 25665379740 (.leaf 12803590800) (.leaf 25684779120))) (.node 25786252800 (.node 25723577880 (.leaf 25716731040) (.leaf 25762376640)) (.node 25814108320 (.leaf 25806718080) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 12703822560 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 11911219320 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 26305559280 (.node 26108580960 (.node 26021035040 (.leaf 25908442560) (.leaf 26072766720)) (.node 26227961760 (.leaf 26115092640) (.leaf 26272303200))) (.node 26486620160 (.node 26411374080 (.leaf 26372071440) (.leaf 26471839680)) (.node 26596549980 (.leaf 26538351840) (.leaf 26615949360))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 26771144400 (.node 26707655520 (.node 26654748120 (.leaf 26647901280) (.leaf 26693546880)) (.node 26737888320 (.leaf 26717423040) (.leaf 26745278560))) (.node 27159132000 (.node 27039751200 (.leaf 27003936960) (.leaf 27046262880)) (.node 27303241680 (.leaf 27203473440) (.leaf 27342544320))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 26625649050 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 27585918360 (.node 27527720220 (.node 27469522080 (.leaf 27417790400) (.leaf 27508320840)) (.node 27556819290 (.leaf 27547119600) (.leaf 27579071520))) (.node 27669058560 (.node 27638825760 (.leaf 27624717120) (.leaf 27648593280)) (.node 27702314640 (.leaf 27676448800) (.leaf 27935107200))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 28334180160 (.node 28257435360 (.node 28134643680 (.leaf 28090302240) (.leaf 28234411920)) (.node 28284296040 (.leaf 28273714560) (.leaf 28318530240))) (.node 28458890460 (.node 28400692320 (.leaf 28348960640) (.leaf 28439491080)) (.node 28487989530 (.leaf 28478289840) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 27970921440 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 27403009920 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 25839974160 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 28866277440 (.node 28579763520 (.node 28555887360 (.leaf 28517088600) (.leaf 28569996000)) (.node 28607619040 (.leaf 28600228800) (.leaf 28633484880))) (.node 29188605600 (.node 29065813920 (.leaf 28966045680) (.leaf 29073204160)) (.node 29249700480 (.leaf 29204884800) (.leaf 29280130880))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 29531399040 (.node 29448258840 (.node 29390060700 (.leaf 29370661320) (.leaf 29409460080)) (.node 29501166240 (.leaf 29487057600) (.leaf 29510933760))) (.node 29797447680 (.node 29564655120 (.leaf 29538789280) (.leaf 29642252640)) (.node 29996984160 (.leaf 29897215920) (.leaf 30004374400))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 29331862560 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 30340630320 (.node 30263032800 (.node 30180870720 (.leaf 30136055040) (.leaf 30211301120)) (.node 30301831560 (.leaf 30292131870) (.leaf 30321230940))) (.node 30442104000 (.node 30418227840 (.leaf 30379429080) (.leaf 30432336480)) (.node 30469959520 (.leaf 30462569280) (.leaf 30495825360))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 31112040960 (.node 30928154400 (.node 30828386160 (.leaf 30728617920) (.leaf 30920329440)) (.node 31050946080 (.leaf 30935544640) (.leaf 31067225280))) (.node 31252401180 (.node 31223302110 (.leaf 31194203040) (.leaf 31233001800)) (.node 31310599320 (.leaf 31271800560) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 30573422880 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 30119775840 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 31659788160 (.node 31401129760 (.node 31373274240 (.leaf 31363506720) (.leaf 31393739520)) (.node 31504593120 (.leaf 31426995600) (.leaf 31530458960))) (.node 31982116320 (.node 31851499680 (.leaf 31759556400) (.leaf 31859324640)) (.node 32154472350 (.leaf 32125373280) (.leaf 32164172040))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 32690726640 (.node 32358165840 (.node 32294676960 (.leaf 32202970800) (.leaf 32332300000)) (.node 32461629200 (.leaf 32435763360) (.leaf 32590958400))) (.node 32913286560 (.node 32782669920 (.leaf 32707354680) (.leaf 32790494880)) (.node 33085642590 (.leaf 33056543520) (.leaf 33095342280))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 32183571420 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 33621896880 (.node 33289336080 (.node 33225847200 (.leaf 33134141040) (.leaf 33263470240)) (.node 33392799440 (.leaf 33366933600) (.leaf 33522128640))) (.node 33987713760 (.node 33721665120 (.leaf 33713840160) (.leaf 33844456800)) (.node 34026512520 (.leaf 34016812830) (.leaf 34045911900))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 34686091440 (.node 34298103840 (.node 34194640480 (.leaf 34157017440) (.leaf 34220506320)) (.node 34553067120 (.leaf 34453298880) (.leaf 34652835360))) (.node 34860685860 (.node 34749580320 (.leaf 34711957280) (.leaf 34775627040)) (.node 34918884000 (.leaf 34880085240) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 19 2 10475665200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 34065311280 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 33114741660 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 31349398080 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 28510241760 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 10575433440 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 19 2 10475665200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (19 * maximumGapScale : ℕ) 21
      (2 * (maximumGapScale / 10) : ℕ) 12803590800 =
      [0, 0, 465585120, 465585120, 1629547920, 1629547920, 2327925600, 12803590800, 12803590800, 16761064320, 16761064320, 20252952720, 20252952720, 23977633680, 23977633680, 29797447680, 29797447680, 30961410480, 30961410480, 39109150080, 39109150080] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 19 2 12803590800 = 10475665200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 19 2 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 19 2 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 19 2 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 19 2 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 19 2 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 19 2 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 19 2 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 19 2 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 19 2 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 19 2 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 19 2 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 19 2 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 19 2 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 19 2 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 19 2 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 19 2 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 19 2 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 19 2 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 19 2 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 19 2 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 19 2 20 phases = true := by
  decide +kernel

theorem exactSample_19_2 :
    ramseyMaxGap ((19 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ)/10) =
      ((10475665200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 19 2 (by decide) 10475665200 12803590800 phases ?_ phasesBound witnessGap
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
