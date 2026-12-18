# Wariorge / Jon: verifier protocol R01

Submit one standalone UTF-8 Lean source under Submissions/ with a unique revision-specific basename (ASCII letters, digits, underscores). Supply a companion .targets file listing each fully-qualified theorem name, one per line (ASCII identifiers). Both files must share the basename. Close all namespaces. Import Mathlib; Lean and Mathlib are v4.19.0. Do not use sorry, admit, custom axioms, native_decide or runtime code. No modifications to workflows or verifier. Keep the intended theorem statement independently reviewed by Jon; a successful audit does not establish equivalence to the informal theorem.

At present an authorized human must commit and push the two files, then retrieve the exact run log (gh run view RUN_ID --log). Do not report machine verification without the actual run record, matching source hash, successful exit and AUDIT PASS for all intended targets. A custom MCP server is a possible next step but is not deployed. Never request GitHub credentials in chat.

For future tool integration: submit(source, targets, revision) -> commit SHA/run ID; status(run ID) -> status and conclusion; diagnostics(run ID) -> complete untruncated compiler output, source hashes, toolchain versions, audit reports. Pending or infrastructure errors are not proof failures. Keep failed revisions and do not overwrite accepted ones.
