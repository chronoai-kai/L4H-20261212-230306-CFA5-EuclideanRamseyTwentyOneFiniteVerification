import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 206926720 (.node 84651840 (.node 35814240 (.leaf 0) (.leaf 77597520)) (.node 133024320 (.leaf 99768240) (.leaf 155195040))) (.node 413853440 (.node 286513920 (.leaf 211629600) (.leaf 290990700)) (.node 532097280 (.leaf 465585120) (.leaf 537213600))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 879438560 (.node 698377680 (.node 620780160 (.leaf 598609440) (.leaf 637116480)) (.node 775975200 (.leaf 750109360) (.leaf 872972100))) (.node 1015822080 (.node 931170240 (.leaf 888844320) (.leaf 1008767760)) (.node 1064194560 (.leaf 1030938480) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 581981400 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 1513151640 (.node 1222160940 (.node 1193061870 (.leaf 1142799840) (.leaf 1217684160)) (.node 1463267520 (.leaf 1396755360) (.leaf 1468383840))) (.node 1596291840 (.node 1551950400 (.leaf 1529779680) (.leaf 1568286720)) (.node 1681279600 (.leaf 1629547920) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 1995364800 (.node 1862340480 (.node 1810608800 (.leaf 1804142340) (.leaf 1820014560)) (.node 1946992320 (.leaf 1939938000) (.leaf 1962108720))) (.node 2095133040 (.node 2028620880 (.leaf 2017535520) (.leaf 2073970080)) (.node 2148854400 (.leaf 2124232110) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 1707145440 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1086365280 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 2612449840 (.node 2460949920 (.node 2399554080 (.leaf 2394437760) (.leaf 2444321880)) (.node 2527462080 (.leaf 2483120640) (.leaf 2560718160))) (.node 2735312580 (.node 2650253760 (.leaf 2638315680) (.leaf 2719997280)) (.node 2751184800 (.leaf 2741779040) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 3080024640 (.node 2948705760 (.node 2878162560 (.leaf 2871108240) (.leaf 2926535040)) (.node 3026303280 (.leaf 2959791120) (.leaf 3055402350))) (.node 3375492120 (.node 3259095840 (.leaf 3155632480) (.leaf 3330724320)) (.node 3414290880 (.leaf 3392120160) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 2793510720 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 3682355040 (.node 3581424000 (.node 3491888400 (.leaf 3458632320) (.leaf 3569485920)) (.node 3666482820 (.leaf 3651167520) (.leaf 3672949280))) (.node 3857705280 (.node 3802278480 (.leaf 3724680960) (.leaf 3809332800)) (.node 3890961360 (.leaf 3879876000) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 4384259880 (.node 4261894560 (.node 4086802720 (.leaf 3986572590) (.leaf 4190266080)) (.node 4323290400 (.leaf 4306662360) (.leaf 4345461120))) (.node 4512594240 (.node 4423058640 (.leaf 4389802560) (.leaf 4486547520)) (.node 4597653060 (.leaf 4539454920) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 3957473520 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 3453089640 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 2327925600 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 4855387680 (.node 4788875520 (.node 4655851200 (.leaf 4613525280) (.leaf 4740503040)) (.node 4811046240 (.leaf 4802878080) (.leaf 4822131600))) (.node 5121436320 (.node 4917742830 (.leaf 4888643760) (.leaf 5017972960)) (.node 5193064800 (.leaf 5147302160) (.leaf 5237832600))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 5544695520 (.node 5354228880 (.node 5315430120 (.leaf 5276631360) (.leaf 5320972800)) (.node 5443764480 (.leaf 5417717760) (.leaf 5528823300))) (.node 5734048320 (.node 5671673280 (.leaf 5587021440) (.leaf 5694464160)) (.node 5753301840 (.leaf 5742216480) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 5254460640 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 6185630880 (.node 6078472400 (.node 5949143200 (.leaf 5819814000) (.leaf 6052606560)) (.node 6139903770 (.leaf 6124235040) (.leaf 6169002840))) (.node 6285399120 (.node 6246600360 (.leaf 6207801600) (.leaf 6252143040)) (.node 6374934720 (.leaf 6348888000) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 6828581760 (.node 6673386720 (.node 6518191680 (.leaf 6475865760) (.leaf 6625634400)) (.node 6717728160 (.leaf 6684472080) (.leaf 6750984240))) (.node 7009642640 (.node 6885758880 (.leaf 6880313440) (.leaf 6983776800)) (.node 7100173080 (.leaf 7071074010) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 6459993540 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 5786557920 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 7345898560 (.node 7216569360 (.node 7177770600 (.leaf 7138971840) (.leaf 7183313280)) (.node 7280058240 (.leaf 7249825440) (.leaf 7306104960))) (.node 7552825280 (.node 7407036000 (.leaf 7391163780) (.leaf 7449361920)) (.node 7604556960 (.leaf 7556804640) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 8031343320 (.node 7811483680 (.node 7682154480 (.leaf 7648898400) (.leaf 7759752000)) (.node 7914947040 (.leaf 7816929120) (.leaf 8002244250))) (.node 8108940840 (.node 8070142080 (.leaf 8047971360) (.leaf 8084250720)) (.node 8180995680 (.leaf 8114483520) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 7615642320 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 8496928440 (.node 8338206240 (.node 8277068800 (.leaf 8237275200) (.leaf 8322334020)) (.node 8483995520 (.leaf 8380532160) (.leaf 8487974880))) (.node 8690922240 (.node 8580068640 (.leaf 8535727200) (.leaf 8613324720)) (.node 8742653920 (.leaf 8738674560) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 9142398720 (.node 9015420960 (.node 8968639680 (.leaf 8933414490) (.leaf 9001312320)) (.node 9045653760 (.leaf 9040111080) (.leaf 9112165920))) (.node 9253504260 (.node 9168445440 (.leaf 9156507360) (.leaf 9208239040)) (.node 9311702400 (.leaf 9269376480) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 8846117280 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 8211228480 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 7116801120 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 4604119520 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 9777287520 (.node 9544494960 (.node 9466897440 (.leaf 9419145120) (.leaf 9511238880)) (.node 9669844800 (.leaf 9622092480) (.leaf 9673824160))) (.node 9932482560 (.node 9864584730 (.leaf 9835485660) (.leaf 9899809920)) (.node 9971281320 (.leaf 9946591200) (.leaf 9976824000))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 10398067680 (.node 10184674500 (.node 10073568960 (.leaf 10048878840) (.leaf 10087677600)) (.node 10346336000 (.leaf 10242872640) (.leaf 10350315360))) (.node 21003062080 (.node 10475665200 (.leaf 10442409120) (.leaf 20980429470)) (.node 21106525440 (.leaf 21009528540) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 10043336160 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 21468647200 (.node 21345287040 (.node 21283891200 (.leaf 21261720480) (.leaf 21300519240)) (.node 21416915520 (.leaf 21350403360) (.leaf 21465924480))) (.node 21670871040 (.node 21595986720 (.leaf 21591509940) (.leaf 21649708080)) (.node 21727305600 (.leaf 21675573920) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 21934232320 (.node 21815988480 (.node 21797848800 (.leaf 21782732400) (.leaf 21804903120)) (.node 21882500640 (.leaf 21846686400) (.leaf 21911599710))) (.node 22215061440 (.node 22115293200 (.leaf 22037695680) (.leaf 22192890720)) (.node 22281573600 (.leaf 22231689480) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 21749476320 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 21184122960 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 22606744160 (.node 22522680180 (.node 22399817440 (.leaf 22397094720) (.leaf 22475063520)) (.node 22580878320 (.leaf 22527156960) (.leaf 22602041280))) (.node 22736073360 (.node 22713902640 (.leaf 22658475840) (.leaf 22729019040)) (.node 22777856640 (.leaf 22747158720) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 23240457240 (.node 23124060960 (.node 22865402560 (.leaf 22842769950) (.leaf 23046463440)) (.node 23162859720 (.leaf 23146231680) (.leaf 23212743840))) (.node 23458327200 (.node 23406233760 (.leaf 23279256000) (.leaf 23453850420)) (.node 23533211520 (.leaf 23512048560) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 22813670880 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 23744841120 (.node 23660189280 (.node 23589646080 (.leaf 23548805280) (.leaf 23645072880)) (.node 23678328960 (.leaf 23667243600) (.leaf 23709026880))) (.node 24055231200 (.node 23796572800 (.leaf 23773940190) (.leaf 23959726560)) (.node 24094029960 (.leaf 24077401920) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 24464381760 (.node 24337404000 (.node 24210426240 (.leaf 24171627480) (.leaf 24326822520)) (.node 24389497440 (.leaf 24385020660) (.leaf 24443218800))) (.node 24576243120 (.node 24479975520 (.leaf 24469084640) (.leaf 24520816320)) (.node 24609499200 (.leaf 24598413840) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 24143914080 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 23537914400 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 22348085760 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 25008572160 (.node 24727743040 (.node 24676011360 (.leaf 24642755280) (.leaf 24705110430)) (.node 24934669760 (.leaf 24890896800) (.leaf 24986401440))) (.node 25141596480 (.node 25075084320 (.leaf 25025200200) (.leaf 25102797720)) (.node 25296791520 (.leaf 25268574240) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 25573925520 (.node 25451986560 (.node 25395552000 (.leaf 25374389040) (.leaf 25400254880)) (.node 25540669440 (.leaf 25529584080) (.leaf 25571367360))) (.node 25822067040 (.node 25631686080 (.leaf 25607181600) (.leaf 25658913280)) (.node 25927271370 (.leaf 25865840000) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 25316190900 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 26326722240 (.node 26199744480 (.node 26033967960 (.leaf 26006254560) (.leaf 26072766720)) (.node 26247361140 (.leaf 26227961760) (.leaf 26305559280))) (.node 26471839680 (.node 26383156800 (.leaf 26331425120) (.leaf 26460754320)) (.node 26505095760 (.leaf 26502537600) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 26965138200 (.node 26797010240 (.node 26590083520 (.leaf 26562856320) (.leaf 26753237280)) (.node 26887540680 (.leaf 26858441610) (.leaf 26937424800))) (.node 27159132000 (.node 27130914720 (.leaf 27003936960) (.leaf 27133266160)) (.node 27236729520 (.leaf 27178531380) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 26538351840 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 25956370440 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 27684407520 (.node 27403009920 (.node 27314327040 (.leaf 27262595360) (.leaf 27391924560)) (.node 27436266000 (.leaf 27433707840) (.leaf 27469522080))) (.node 27868595040 (.node 27789611850 (.leaf 27714566880) (.leaf 27818710920)) (.node 27935107200 (.leaf 27896308440) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 28367436240 (.node 28167899760 (.node 28090302240 (.leaf 28064436400) (.leaf 28109701620)) (.node 28284296040 (.leaf 28193765600) (.leaf 28323094800))) (.node 28720782090 (.node 28615577760 (.leaf 28400692320) (.leaf 28645737120)) (.node 28827478680 (.leaf 28799765280) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 28062084960 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 29298606480 (.node 29040871860 (.node 28995606640 (.leaf 28993255200) (.leaf 29021472480)) (.node 29124935840 (.leaf 29099070000) (.leaf 29254265040))) (.node 29564655120 (.node 29538789280 (.leaf 29331862560) (.leaf 29546748000)) (.node 29651952330 (.leaf 29622853260) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 29972042100 (.node 29836246440 (.node 29758648920 (.leaf 29730935520) (.leaf 29797447680)) (.node 29924425440 (.leaf 29863959840) (.leaf 29952642720))) (.node 30185435280 (.node 30048147360 (.leaf 30030240240) (.leaf 30056106080)) (.node 30263032800 (.leaf 30229776720) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 17 2 9311702400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 29670469920 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 28866277440 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 27257892480 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 24640197120 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 9415165760 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 17 2 9311702400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (17 * maximumGapScale : ℕ) 21
      (2 * (maximumGapScale / 10) : ℕ) 7682154480 =
      [0, 1396755360, 2560718160, 2560718160, 11872420560, 11872420560, 12338005680, 16295479200, 16295479200, 17459442000, 17459442000, 19321782480, 22348085760, 27469522080, 27469522080, 29099070000, 31426995600, 34918884000, 34918884000, 38643564960, 38643564960] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 17 2 7682154480 = 9311702400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 17 2 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 17 2 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 17 2 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 17 2 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 17 2 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 17 2 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 17 2 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 17 2 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 17 2 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 17 2 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 17 2 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 17 2 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 17 2 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 17 2 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 17 2 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 17 2 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 17 2 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 17 2 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 17 2 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 17 2 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 17 2 20 phases = true := by
  decide +kernel

theorem exactSample_17_2 :
    ramseyMaxGap ((17 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ)/10) =
      ((9311702400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 17 2 (by decide) 9311702400 7682154480 phases ?_ phasesBound witnessGap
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
