import type { ExhibitStatus } from "../types/exhibit";

export function StatusBadge({
  status,
  claimedElsewhere,
}: {
  status: ExhibitStatus;
  claimedElsewhere: boolean;
}) {
  if (status === "merged") {
    return (
      <span className="inline-flex items-center gap-1.5 font-mono text-[11px] font-medium text-[#111111] whitespace-nowrap">
        <span className="h-1.5 w-1.5 bg-[#D9381E]" />
        Merged
      </span>
    );
  }
  if (status === "open_pr") {
    return (
      <span className="inline-flex items-center gap-1.5 font-mono text-[11px] font-medium text-[#111111] whitespace-nowrap">
        <span className="h-1.5 w-1.5 bg-[#111111]" />
        Open PR
      </span>
    );
  }
  if (claimedElsewhere || status === "superseded") {
    return (
      <span className="inline-flex items-center font-mono text-[11px] text-[#666666] whitespace-nowrap">
        Claimed Elsewhere
      </span>
    );
  }
  return (
    <span className="inline-flex items-center font-mono text-[11px] text-[#111111] whitespace-nowrap">
      Unclaimed Archive
    </span>
  );
}
