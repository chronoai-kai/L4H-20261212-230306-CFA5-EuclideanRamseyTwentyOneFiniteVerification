import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 669278610 (.node 290990700 (.node 199536480 (.node 193993800 (.leaf 51731680) .empty) (.leaf 232792560)) (.node 399072960 (.leaf 322328160) (.leaf 620780160))) (.node 1241560320 (.node 1163962800 (.node 846518400 (.leaf 739458720) .empty) (.leaf 1185125760)) (.node 1463267520 (.leaf 1338557220) (.leaf 1523733120))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2646483840 (.node 2095133040 (.node 1716845130 (.node 1707145440 (.leaf 1662804000) .empty) (.leaf 1862340480)) (.node 2327925600 (.leaf 2289126840) (.leaf 2431388960))) (.node 2972581920 (.node 2793510720 (.leaf 2764411650) (.leaf 2926535040)) (.node 3126071520 (.leaf 3000437440) (.leaf 3142699560))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1647455040 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4306662360 (.node 3811978170 (.node 3724680960 (.node 3621217600 (.leaf 3336693360) .empty) (.leaf 3757937040)) (.node 4241997760 (.leaf 4190266080) (.leaf 4297708800))) (.node 4698177120 (.node 4384259880 (.leaf 4359569760) (.leaf 4389802560)) (.node 4859544690 (.leaf 4811046240) (.leaf 5021668080))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5837721120 (.node 5431826400 (.node 5354228880 (.node 5317472160 (.leaf 5237832600) .empty) (.leaf 5375391840)) (.node 5653533600 (.leaf 5622835680) (.leaf 5696570880))) (.node 6463416960 (.node 6000874880 (.leaf 5897411520) (.leaf 6285399120)) (.node 6828581760 (.leaf 6621655040) (.leaf 6917264640))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5036784480 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3259095840 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7914947040 (.node 7332965640 (.node 7190703520 (.node 7162848000 (.leaf 7116801120) .empty) (.leaf 7230263040)) (.node 7526959440 (.leaf 7449361920) (.leaf 7759752000))) (.node 8487974880 (.node 8211228480 (.node 8096007920 (.leaf 7997109120) .empty) (.leaf 8380532160)) (.node 8580068640 (.leaf 8549835840) (.leaf 8846117280))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9932482560 (.node 9544494960 (.node 9211934160 (.node 9140171040 (.leaf 9001312320) .empty) (.leaf 9428098680)) (.node 9813101760 (.leaf 9570360800) (.leaf 9843799680))) (.node 21383659440 (.node 20978717760 (.leaf 10475665200) (.leaf 21261720480)) (.node 21707906220 (.leaf 21416915520) (.leaf 21745563840))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8888443200 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 22755472740 (.node 22348085760 (.node 22015524960 (.node 21954129120 (.leaf 21882500640) .empty) (.leaf 22127545440)) (.node 22647390480 (.leaf 22512409920) (.leaf 22710207520))) (.node 23617863360 (.node 22852469640 (.leaf 22813670880) (.leaf 23279256000)) (.node 23803039260 (.leaf 23744841120) (.leaf 23900036160))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 24798533760 (.node 24542987040 (.node 24365621280 (.node 24210426240 (.leaf 24184560400) .empty) (.leaf 24520816320)) (.node 24742523520 (.leaf 24604382880) (.leaf 24753608880))) (.node 24947602680 (.node 24850605780 (.leaf 24819268320) (.leaf 24908803920)) (.node 25658913280 (.leaf 25089864800) (.leaf 25839974160))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 23956470720 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 21804903120 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6983776800 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 26837656560 (.node 26383156800 (.node 26144395200 (.node 26006254560 (.leaf 25995169200) .empty) (.leaf 26205791040)) (.node 26564217680 (.leaf 26538351840) (.leaf 26792307360))) (.node 27469522080 (.node 27003936960 (.node 26945738820 (.leaf 26848741920) .empty) (.leaf 27130914720)) (.node 27896308440 (.leaf 27808129440) (.leaf 27935107200))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 28794648960 (.node 28400692320 (.node 28101387600 (.node 28090302240 (.leaf 28038570560) .empty) (.leaf 28236368160)) (.node 28659350720 (.leaf 28621232640) (.leaf 28733253120))) (.node 29040871860 (.node 28982673720 (.leaf 28943874960) (.leaf 29003214240)) (.node 29487057600 (.leaf 29365118640) (.leaf 29770060320))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 27993305340 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 30643966080 (.node 30119775840 (.node 30030240240 (.node 29996984160 (.leaf 29991441480) .empty) (.leaf 30088438380)) (.node 30418227840 (.leaf 30196520640) (.leaf 30573422880))) (.node 31136004900 (.node 30982573440 (.leaf 30961410480) (.leaf 31039008000)) (.node 31321180800 (.leaf 31292220960) (.leaf 31444902720))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 32561859330 (.node 32086574520 (.node 31659788160 (.node 31514292810 (.leaf 31504593120) .empty) (.leaf 31892580720)) (.node 32183571420 (.leaf 32125373280) (.leaf 32228836640))) (.node 32940147240 (.node 32770029600 (.leaf 32590958400) (.leaf 32923519200)) (.node 33134141040 (.leaf 33056543520) (.leaf 33418665280))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 31460251680 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 29849179360 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 34310041920 (.node 34095156480 (.node 33987713760 (.node 33609425850 (.leaf 33555384720) .empty) (.leaf 34039445440)) (.node 34187250240 (.leaf 34181707560) (.leaf 34220506320))) (.node 34727172480 (.node 34608493920 (.leaf 34495624800) (.leaf 34656992370)) (.node 34834232160 (.leaf 34819115760) (.leaf 35035280280))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 35694859200 (.node 35494018560 (.node 35229274080 (.node 35172839520 (.leaf 35151676560) .empty) (.leaf 35450981280)) (.node 35635168800 (.leaf 35513798320) (.leaf 35650517760))) (.node 36260864640 (.node 35850054240 (.leaf 35704558890) (.leaf 36082846800)) (.node 36714712320 (.leaf 36419102720) (.leaf 36781224480))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 35114919840 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 37712394720 (.node 37130413320 (.node 37027710720 (.node 36988151200 (.leaf 36960295680) .empty) (.leaf 37113785280)) (.node 37324407120 (.leaf 37246809600) (.leaf 37557199680))) (.node 38177979840 (.node 37893455600 (.leaf 37785908160) (.leaf 38008676160)) (.node 38347283520 (.leaf 38285422560) (.leaf 38377516320))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 39641247360 (.node 39225546360 (.node 39009381840 (.node 38798760000 (.leaf 38685890880) .empty) (.leaf 39024498240)) (.node 39367808480 (.leaf 39341942640) (.leaf 39610549440))) (.node 40904978400 (.node 40273112880 (.leaf 39729930240) (.leaf 40816295520)) (.node 41178417280 (.leaf 40935676320) (.leaf 41320679400))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 38643564960 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 36914248800 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 33522128640 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 25898172300 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 42537549600 (.node 42168709440 (.node 41902660800 (.node 41860334880 (.leaf 41747465760) .empty) (.leaf 41984822880)) (.node 42260803200 (.leaf 42198942240) (.leaf 42368245920))) (.node 43415812440 (.node 42989026080 (.node 42833831040 (.leaf 42751668960) .empty) (.leaf 43299416160)) (.node 43558074560 (.leaf 43518515040) (.leaf 43585930080))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 44747903200 (.node 44127123040 (.node 43831513440 (.node 43800815520 (.leaf 43765001280) .empty) (.leaf 43920196320)) (.node 44285361120 (.leaf 44279595360) (.leaf 44463378960))) (.node 45368683360 (.node 45125942400 (.leaf 45095244480) (.leaf 45316951680)) (.node 45510945480 (.leaf 45394549200) (.leaf 45711993600))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 43631976960 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 46990841040 (.node 46389208320 (.node 46092926880 (.node 46050600960 (.leaf 45937731840) .empty) (.leaf 46358975520)) (.node 46558512000 (.leaf 46451069280) (.leaf 46936799910))) (.node 47489682240 (.node 47127560480 (.leaf 47024097120) (.leaf 47412084720)) (.node 47622706560 (.leaf 47606078520) (.leaf 47748340640))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 48886437600 (.node 48317389120 (.node 47984366430 (.node 47955267360 (.leaf 47822243040) .empty) (.leaf 48102294240)) (.node 48459651240 (.leaf 48420852480) (.leaf 48653645040))) (.node 49101323040 (.node 49041632640 (.leaf 49031932950) (.leaf 49085974080)) (.node 49225044960 (.leaf 49222693520) (.leaf 49242473280))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 47776196160 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 45727110000 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 50240867040 (.node 49902259680 (.node 49584815280 (.node 49563652320 (.leaf 49507217760) .empty) (.leaf 49701211560)) (.node 50079499470 (.leaf 50009319360) (.leaf 50127997920))) (.node 50554784280 (.node 50515985520 (.node 50457787380 (.leaf 50426449920) .empty) (.leaf 50549241600)) (.node 50748778080 (.leaf 50697046400) (.leaf 50773282560))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 51751576800 (.node 51505353900 (.node 51181107120 (.node 51127065990 (.leaf 51059168160) .empty) (.leaf 51214363200)) (.node 51602350800 (.leaf 51543011520) (.leaf 51679948320))) (.node 52507655200 (.node 52145533440 (.leaf 51812972640) (.leaf 52444838160)) (.node 52611118560 (.leaf 52552920420) (.leaf 52649917320))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 50776165440 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 54163068960 (.node 53658685080 (.node 53415311040 (.node 53291589120 (.leaf 53276240160) .empty) (.leaf 53600486940)) (.node 53753918400 (.leaf 53697483840) (.leaf 53982008080))) (.node 54551056560 (.node 54340434720 (.leaf 54318264000) (.leaf 54539971200)) (.node 54616716000 (.leaf 54595981440) (.leaf 54648053460))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 55803702240 (.node 55456360960 (.node 54887312480 (.node 54745050360 (.leaf 54739507680) .empty) (.leaf 55249434240)) (.node 55695619980 (.leaf 55637421840) (.leaf 55792616880))) (.node 56180604480 (.node 56003238720 (.leaf 55941842880) (.leaf 56077141120)) (.node 56500123680 (.leaf 56335799520) (.leaf 56635104240))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 54706251600 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 53076703680 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 49285510560 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 57836018240 (.node 57605577120 (.node 56928362400 (.node 56801384640 (.leaf 56743186500) .empty) (.leaf 57266969760)) (.node 57732554880 (.leaf 57693756120) (.leaf 57790753020))) (.node 58456798400 (.node 58033815840 (.node 57898835280 (.leaf 57887749920) .empty) (.leaf 58198140000)) (.node 58592096640 (.leaf 58530700800) (.leaf 58741322640))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 59885886060 (.node 59646627040 (.node 59077578560 (.node 58896517680 (.leaf 58838319540) .empty) (.leaf 59284505280)) (.node 59794431840 (.leaf 59788889160) (.leaf 59827687920))) (.node 60370870560 (.node 59993968320 (.leaf 59917223520) (.leaf 60215675520)) (.node 60758858160 (.leaf 60441413760) (.leaf 60780021120))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 58800661920 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 61981019100 (.node 61257699360 (.node 61118628480 (.node 61089668640 (.leaf 60933452580) .empty) (.leaf 61242350400)) (.node 61884022200 (.leaf 61457235840) (.leaf 61922820960))) (.node 62388406080 (.node 62089101360 (.leaf 62026284320) (.leaf 62359307010)) (.node 62720966880 (.leaf 62567477280) (.leaf 62782362720))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 63785161440 (.node 63406873530 (.node 63319576320 (.node 63028585620 (.leaf 62931588720) .empty) (.leaf 63352832400)) (.node 63757774080 (.leaf 63474771360) (.leaf 63760656960))) (.node 64017954000 (.node 63979155240 (.leaf 63836893120) (.leaf 63984697920)) (.node 64293072480 (.leaf 64107489600) (.leaf 64405941600))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 62853991200 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 60836455680 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 65291466240 (.node 64949124240 (.node 64631679840 (.node 64616563440 (.leaf 64524620160) .empty) (.leaf 64832727960)) (.node 65026721760 (.leaf 64970287200) (.leaf 65248428960))) (.node 65492306880 (.node 65432616480 (.leaf 65311246000) (.leaf 65447965440)) (.node 65647501920 (.leaf 65502006570) (.leaf 65880294480))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 66911232960 (.node 66578672160 (.node 66216550400 (.node 66074288280 (.leaf 66058312320) .empty) (.leaf 66549573090)) (.node 66757743360 (.leaf 66711696480) (.leaf 66785598880))) (.node 67509842400 (.node 67044257280 (.leaf 66927861000) (.leaf 67121854800)) (.node 67690903280 (.leaf 67583355840) (.leaf 67975427520))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 65996690760 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 69139390320 (.node 68596207680 (.node 68441012640 (.node 68174964000 (.leaf 68144731200) .empty) (.leaf 68483338560)) (.node 68821945920 (.leaf 68806829520) (.leaf 69022994040))) (.node 69438695040 (.node 69216987840 (.leaf 69165256160) (.leaf 69407997120)) (.node 70070560560 (.leaf 69786036320) (.leaf 70254344160))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 71544913440 (.node 70975864960 (.node 70768938240 (.node 70733124000 (.leaf 70702426080) .empty) (.leaf 70901962560)) (.node 71118127080 (.leaf 71015424480) (.leaf 71234523360))) (.node 71966157120 (.node 71700108480 (.leaf 71657782560) (.leaf 71782270560)) (.node 72058250880 (.leaf 71996389920) (.leaf 72165693600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 53 64 30263032800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 70613743200 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 68082870240 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 64454440050 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 56646189600 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 41608607040 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 53 64 30263032800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (64 * (maximumGapScale / 10) : ℕ) 72165693600 =
      [0, 0, 6983776800, 6983776800, 9311702400, 17692234560, 17692234560, 19554575040, 19554575040, 36315639360, 36315639360, 42833831040, 42833831040, 73096863840, 73096863840, 89857928160, 89857928160, 117793035360, 117793035360, 121983301440, 121983301440] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 64 72165693600 = 30263032800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 53 64 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 53 64 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 53 64 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 53 64 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 53 64 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 53 64 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 53 64 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 53 64 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 53 64 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 53 64 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 53 64 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 53 64 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 53 64 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 53 64 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 53 64 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 53 64 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 53 64 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 53 64 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 53 64 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 53 64 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 53 64 20 phases = true := by
  decide +kernel

theorem exactSample_53_64 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((64 : ℕ) : ℝ)/10) =
      ((30263032800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 53 64 (by decide) 30263032800 72165693600 phases ?_ phasesBound witnessGap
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
